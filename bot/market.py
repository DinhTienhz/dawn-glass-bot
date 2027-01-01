"""Phase 1B: Dawnglass Market selling, pricing and safety rules.

Pure decision logic (no I/O) so it can be unit-tested offline. Bot.py handles the
REST calls and state persistence.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Optional

LOT_SIZES = (1, 10, 100)
MAX_LISTING_PRICE = 2147483647

# Never auto-sell (owner assets / keepsakes / boss cards handled separately).
NEVER_SELL_DEFS = {"trail_horse", "hearth_hound"}

# Explicit set of all Boss Monster Cards (jackpot owner-review assets; never auto-sell).
BOSS_CARD_DEFS = frozenset({
    "old_wickroot_card",
    "broodmother_vitralis_card",
    "splitjaw_matron_card",
    "amberheart_warden_card",
    "amberheart_matron_card",
    "unremembered_guide_card",
    "crownless_stag_card",
})

BOSS_CARD_NAME_MARKERS = (
    "old wickroot",
    "broodmother",
    "splitjaw matron",
    "resin warden",
    "amberheart matron",
    "unremembered guide",
    "crownless stag",
)

KEY_MIN_UNIT_PRICE = {
    "rootglass": 40,
    "amberheart": 90,
    "crownless": 180,
}


@dataclass
class ListingCandidate:
    item_id: str
    definition_id: str
    quantity: int
    category: str
    rarity: str
    min_total: int
    reason: str = ""

    def as_dict(self) -> dict[str, Any]:
        return {
            "item_id": self.item_id,
            "definition_id": self.definition_id,
            "quantity": self.quantity,
            "category": self.category,
            "rarity": self.rarity,
            "min_total": self.min_total,
        }


@dataclass
class BankOverflowCandidate:
    item_id: str
    definition_id: str
    quantity: int
    rarity: str
    merges_existing: bool = False
    reason: str = ""


@dataclass
class PriceQuote:
    ok: bool
    target_total: int = 0
    floor_total: int = 0
    step: int = 1
    min_total: int = 0
    reason: str = ""
    fee: int = 0
    fee_ratio: float = 0.0
    expected_net: int = 0
    volume: int = 0
    week_unit: Optional[float] = None


def _pos_float(val: Any) -> Optional[float]:
    if val is None:
        return None
    try:
        f = float(val)
    except (TypeError, ValueError):
        return None
    if not math.isfinite(f) or f <= 0.0:
        return None
    return f


def has_real_liquidity(
    prices: Optional[dict[str, Any]],
    *,
    min_volume: int = 1,
    strict_require_week: bool = False,
) -> bool:
    """Check whether price intel indicates real market demand (not a zero-volume troll floor).

    When `prices` is empty/lacks `volume` (legacy callers/tests), returns True so callers
    can fall back to live catalog offers. When live API `volume` is present, requires
    volume >= min_volume (or positive week average when min_volume <= 1 and not strict).
    """
    if not isinstance(prices, dict) or "volume" not in prices:
        return not strict_require_week
    vol = int(prices.get("volume") or 0)
    week = _pos_float(prices.get("week"))
    if strict_require_week:
        return vol >= max(1, int(min_volume)) and week is not None
    if vol >= max(1, int(min_volume)):
        return True
    if int(min_volume) <= 1 and week is not None and vol > 0:
        return True
    return False


_TIER1_RESOURCE_FLOORS: dict[str, float] = {
    "oak_log": 1.0,
    "iron_ore": 1.0,
    "moss_fibre": 1.0,
    "oak_plank": 1.5,
    "iron_ingot": 2.0,
    "simple_iron_rivets": 1.0,
    "ironbark_log": 1.5,
    "glass_quartz": 2.0,
    "silverfin": 2.0,
    "amberwood": 3.0,
    "echo_copper": 3.0,
    "ember_eel": 3.0,
    "paleheart_timber": 5.0,
    "memory_silver": 5.0,
    "glass_carp": 5.0,
}


def max_listings(level: int) -> int:
    return 5 + max(0, int(level)) // 2


def listing_fee(total_price: int) -> int:
    return max(1, math.ceil(int(total_price) * 0.01))


def fee_ratio(total_price: int) -> float:
    if total_price <= 0:
        return 1.0
    return listing_fee(total_price) / total_price


def is_key_item(def_id: str, item_def: Optional[dict[str, Any]]) -> bool:
    """Detect dungeon/vault keys even when catalog marks them as type='resource' (e.g. rootglass_burrow_key)."""
    d = item_def or {}
    if str(d.get("type", "")).lower() == "key":
        return True
    return str(def_id or "").lower().endswith("_key")


def is_boss_card(def_id: str, item_def: Optional[dict[str, Any]]) -> bool:
    def_low = str(def_id or "").lower()
    if def_low in BOSS_CARD_DEFS:
        return True
    d = item_def or {}
    item_type = str(d.get("type", "")).lower()
    if item_type and item_type != "card":
        return False
    if not item_type and not def_low.endswith("_card"):
        return False
    desc = str(d.get("description", "")).lower()
    name = str(d.get("name", "")).lower()
    if "boss card" in desc:
        return True
    return any(marker in name or marker.replace(" ", "_") in def_low for marker in BOSS_CARD_NAME_MARKERS)


def is_never_sell(
    item: dict[str, Any],
    item_def: Optional[dict[str, Any]],
    *,
    reserved_defs: Optional[set[str]] = None,
) -> bool:
    """Hard guards: equipped/bound/favorite/card-inserted/mount-pet/boss card/reserved."""
    d = item_def or {}
    def_id = str(item.get("definitionId") or item.get("itemId") or "")
    if item.get("equipped"):
        return True
    if item.get("bound") or d.get("bound") or item.get("favorite"):
        return True
    if item.get("insertedCards") or item.get("cards"):
        return True
    if str(item.get("slot") or d.get("slot") or "").lower() in ("mount", "pet"):
        return True
    if def_id in NEVER_SELL_DEFS:
        return True
    if is_boss_card(def_id, d):
        return True
    if reserved_defs and def_id in reserved_defs:
        return True
    return False


def choose_lot(available_quantity: int, def_id: str) -> int:
    """Fixed lots for stackables (1/10/100); equipment is always 1."""
    qty = max(0, int(available_quantity or 0))
    if def_id == "memory_dust":
        if qty >= 100:
            return 100
        return 0
    if qty >= 100:
        return 100
    if qty >= 10:
        return 10
    return 0


def unit_min_price(def_id: str, item_def: Optional[dict[str, Any]], level: int) -> float:
    """Fallback floor unit price (gold) by item family & item tier (not inflated by char level)."""
    d = item_def or {}
    if def_id == "memory_dust":
        return 1.5
    if def_id in _TIER1_RESOURCE_FLOORS:
        return _TIER1_RESOURCE_FLOORS[def_id]
    item_type = str(d.get("type", "")).lower()
    if is_key_item(def_id, d):
        for prefix, price in KEY_MIN_UNIT_PRICE.items():
            if def_id.startswith(prefix):
                return float(price)
        return 30.0
    if item_type == "card":
        return 100.0
    # Use item's own level/rarity when available so a Lv17 char can still sell liquid low-tier mats
    item_lvl = d.get("itemLevel") or d.get("requiredCharacterLevel") or d.get("requiredLevel")
    rarity = str(d.get("rarity") or "").lower()
    if item_lvl is not None:
        eff_lv = int(item_lvl)
        if eff_lv < 5:
            base = 2.0
        elif eff_lv < 15:
            base = 4.0
        elif eff_lv < 30:
            base = 8.0
        else:
            base = 18.0
    elif rarity in ("common", "uncommon", "rare"):
        base = {"common": 2.0, "uncommon": 4.0, "rare": 8.0}[rarity]
    else:
        if level < 5:
            base = 2.0
        elif level < 15:
            base = 4.0
        elif level < 30:
            base = 8.0
        else:
            base = 18.0
    if item_type == "consumable":
        base *= 1.15
    return base


def equipment_min_price(item: dict[str, Any], item_def: Optional[dict[str, Any]], level: int) -> int:
    d = item_def or {}
    roll = item.get("equipmentRoll") or {}
    item_level = int(roll.get("itemLevel") or d.get("itemLevel") or level or 1)
    card_slots = int(item.get("cardSlots") or 0)
    if card_slots >= 3:
        return max(150, item_level * 30)
    if card_slots == 2:
        return max(50, item_level * 12)
    affixes = roll.get("affixes") or []
    if any(int(a.get("tier") or 0) >= 3 for a in affixes if isinstance(a, dict)):
        return max(35, item_level * 8)
    return max(5, item_level * 2)


def _flatten_catalog_offers(market_resp: Optional[dict[str, Any]], definition_id: str) -> list[dict[str, Any]]:
    offers: list[dict[str, Any]] = []
    resp = market_resp if isinstance(market_resp, dict) else {}
    for entry in resp.get("catalog") or []:
        if not isinstance(entry, dict):
            continue
        if entry.get("definitionId") not in (None, definition_id):
            continue
        for offer in entry.get("offers") or []:
            if not isinstance(offer, dict):
                continue
            listing = offer.get("listing") or {}
            if str(listing.get("status", "ACTIVE")).upper() != "ACTIVE":
                continue
            qty = int(offer.get("quantity") or listing.get("quantity") or 1)
            total = int(offer.get("totalPrice") or listing.get("totalPrice") or 0)
            unit_raw = offer.get("unitPrice")
            if unit_raw is None:
                unit_raw = listing.get("unitPrice")
            unit = float(unit_raw) if unit_raw is not None else 0.0
            if unit <= 0.0 and total > 0 and qty > 0:
                unit = total / float(qty)
            lid = str(listing.get("id") or offer.get("id") or "")
            offers.append({"id": lid, "quantity": qty, "totalPrice": total, "unitPrice": unit})
    return offers


def price_stackable(
    definition_id: str,
    lot: int,
    market_resp: Optional[dict[str, Any]],
    prices: Optional[dict[str, Any]],
    min_unit: float,
    policy: Any,
    *,
    min_volume_override: Optional[int] = None,
    strict_require_week: bool = False,
) -> PriceQuote:
    """Price a stackable lot in gold with liquidity gate, anti-dump guard, and week-avg cap."""
    if int(lot) not in LOT_SIZES:
        return PriceQuote(ok=False, reason="invalid_lot")
    prices_d = prices if isinstance(prices, dict) else {}
    min_total = max(1, int(math.ceil(float(min_unit) * lot)))
    vol = int(prices_d.get("volume") or 0)
    week_f = _pos_float(prices_d.get("week"))
    req_vol = int(
        min_volume_override
        if min_volume_override is not None
        else getattr(policy, "market_min_volume", 1)
    )
    offers = _flatten_catalog_offers(market_resp, definition_id)
    exact = [o for o in offers if o["quantity"] == lot and o["totalPrice"] > 0]
    floor: Optional[int] = None
    if exact:
        floor = min(o["totalPrice"] for o in exact)
    elif offers:
        units = [o["unitPrice"] for o in offers if o["unitPrice"] > 0]
        if units:
            floor = int(round(min(units) * lot))
    if floor is None:
        lowest = _pos_float(prices_d.get("lowest"))
        if lowest is not None:
            floor = int(round(lowest * lot))
        elif week_f is not None:
            floor = int(round(week_f * lot * 1.05))
    if not floor or floor <= 0:
        return PriceQuote(ok=False, min_total=min_total, reason="no_market_price", volume=vol, week_unit=week_f)
    if not has_real_liquidity(prices_d, min_volume=req_vol, strict_require_week=strict_require_week):
        return PriceQuote(
            ok=False, floor_total=floor, min_total=min_total, reason="illiquid_zero_volume",
            volume=vol, week_unit=week_f,
        )

    dump_guard = week_f is not None and floor < week_f * lot * 0.65
    if dump_guard:
        hinted = int(round(week_f * lot * 0.95))
        target = max(min_total, hinted)
        step = 0
    else:
        step = 1 if floor < 100 else (5 if floor < 500 else 10)
        target = max(min_total, floor - step)
        # Overpriced ask clamp: when weekly clearing volume is strong (>=5), don't mirror
        # inflated asks far above the realized week average (e.g. singing_sap 1169g vs 751g week).
        over_ratio = float(getattr(policy, "market_max_over_week_ratio", 1.25) or 1.25)
        min_wk_vol = int(getattr(policy, "market_overpriced_week_min_volume", 5) or 5)
        if week_f is not None and vol >= min_wk_vol and floor > week_f * lot * over_ratio:
            anchored = max(min_total, int(round(week_f * lot * 1.10)))
            if anchored < target:
                target = anchored
    return _validate_quote(target, floor, step, min_total, policy, volume=vol, week_unit=week_f)


def price_equipment(
    item: dict[str, Any],
    market_resp: Optional[dict[str, Any]],
    prices: Optional[dict[str, Any]],
    min_total: int,
    policy: Any,
    *,
    strict_require_week: bool = False,
) -> PriceQuote:
    """Price a single equipment instance; never compare 2-3 slot against 0-slot floor."""
    resp = market_resp if isinstance(market_resp, dict) else {}
    prices_d = prices if isinstance(prices, dict) else {}
    vol = int(prices_d.get("volume") or 0)
    week_f = _pos_float(prices_d.get("week"))
    offers = resp.get("equipment") or []
    valid = [
        o for o in offers
        if isinstance(o, dict)
        and str(o.get("status", "ACTIVE")).upper() == "ACTIVE"
        and int(o.get("totalPrice") or 0) > 0
    ]
    card_slots = int(item.get("cardSlots") or 0)
    premium = 1.8 if card_slots == 2 else (3.0 if card_slots >= 3 else 1.0)
    same_slots = [
        o for o in valid
        if int((o.get("item") or {}).get("cardSlots", o.get("cardSlots", 0)) or 0) == card_slots
    ]
    if "volume" in prices_d and vol <= 0 and week_f is None and len(same_slots) < 2:
        return PriceQuote(
            ok=False, min_total=min_total, reason="illiquid_zero_volume",
            volume=vol, week_unit=week_f,
        )
    if strict_require_week and (vol <= 0 or week_f is None):
        return PriceQuote(
            ok=False, min_total=min_total, reason="illiquid_zero_volume",
            volume=vol, week_unit=week_f,
        )
    floor: Optional[int] = None
    if same_slots:
        floor = min(int(o["totalPrice"]) for o in same_slots)
    elif valid:
        base = min(int(o["totalPrice"]) for o in valid)
        floor = int(round(base * premium))
    else:
        lowest = _pos_float(prices_d.get("lowest"))
        if lowest is not None:
            floor = int(round(lowest * premium))
        elif week_f is not None:
            floor = int(round(week_f * 1.05 * premium))
    if not floor or floor <= 0:
        return PriceQuote(ok=False, min_total=min_total, reason="no_market_price", volume=vol, week_unit=week_f)
    if week_f is not None and floor < week_f * 0.65:
        target = max(min_total, int(round(week_f * 0.95)))
        step = 0
    else:
        step = 1 if floor < 100 else (5 if floor < 500 else 10)
        target = max(min_total, floor - step)
        # Prevent extreme troll asks on equipment (e.g. 1970g vs 100g week avg)
        if week_f is not None and floor > week_f * premium * 2.5:
            capped = max(min_total, int(round(week_f * premium * 1.5)))
            if capped < target:
                target = capped
    return _validate_quote(target, floor, step, min_total, policy, volume=vol, week_unit=week_f)


def _validate_quote(
    target: int,
    floor: int,
    step: int,
    min_total: int,
    policy: Any,
    *,
    volume: int = 0,
    week_unit: Optional[float] = None,
) -> PriceQuote:
    if target <= 0 or target > MAX_LISTING_PRICE:
        return PriceQuote(
            ok=False, target_total=target, floor_total=floor, min_total=min_total,
            reason="invalid_target_price", volume=volume, week_unit=week_unit,
        )
    if target < int(min_total):
        return PriceQuote(
            ok=False, floor_total=floor, min_total=min_total,
            reason="below_min_price", volume=volume, week_unit=week_unit,
        )
    min_listing_total = int(getattr(policy, "market_min_listing_total_gold", 20))
    if target < min_listing_total:
        return PriceQuote(
            ok=False, target_total=target, floor_total=floor, min_total=min_total,
            reason="below_min_listing_total", volume=volume, week_unit=week_unit,
        )
    fee = listing_fee(target)
    ratio = fee / target
    if ratio > 0.05:
        return PriceQuote(
            ok=False, target_total=target, floor_total=floor, min_total=min_total,
            reason="fee_over_5pct", fee=fee, fee_ratio=ratio,
            volume=volume, week_unit=week_unit,
        )
    expected_net = target - fee
    min_net = int(getattr(policy, "market_min_net_profit_gold", 19)) if min_listing_total > 0 else 1
    if expected_net < min_net:
        return PriceQuote(
            ok=False, target_total=target, floor_total=floor, min_total=min_total,
            reason="below_min_net_profit", fee=fee, fee_ratio=ratio,
            expected_net=expected_net, volume=volume, week_unit=week_unit,
        )
    return PriceQuote(
        ok=True, target_total=target, floor_total=floor, step=step,
        min_total=min_total, fee=fee, fee_ratio=ratio,
        expected_net=expected_net, volume=volume, week_unit=week_unit,
    )


def select_stackable_candidates(
    char: dict[str, Any],
    catalog_items: dict[str, Any],
    policy: Any,
    *,
    reserved_defs: Optional[set[str]] = None,
) -> list[ListingCandidate]:
    """Pick stackable lots worth listing (resource/consumable/key/card/memory_dust)."""
    out: list[ListingCandidate] = []
    level = int(char.get("level") or 1)
    keeps = dict(getattr(policy, "market_reserve_keep_items", {}) or {})
    dungeon_prep_protect = level >= 14 and bool(getattr(policy, "enable_dungeon_farm", True))
    dungeon_meals_req = int(getattr(policy, "dungeon_min_hp_meals", 14) or 14)
    cur_chowder = 0
    if dungeon_prep_protect:
        for it in char.get("inventory") or []:
            if isinstance(it, dict) and not it.get("equipped"):
                if str(it.get("definitionId") or it.get("itemId") or "") == "silverfin_chowder":
                    q_c = it.get("quantity")
                    cur_chowder += 1 if q_c is None else int(q_c)
    seen_item_ids: set[str] = set()
    for item in char.get("inventory") or []:
        inst_id = str(item.get("id") or "").strip()
        if not inst_id or inst_id in seen_item_ids:
            continue
        def_id = str(item.get("definitionId") or item.get("itemId") or "")
        item_def = catalog_items.get(def_id) or {}
        item_type = str(item_def.get("type") or "").lower()
        key_item = is_key_item(def_id, item_def)
        if not key_item and item_type not in ("resource", "consumable", "key", "card"):
            continue
        if is_never_sell(item, item_def, reserved_defs=reserved_defs):
            continue
        raw_qty = item.get("quantity")
        qty = 1 if raw_qty is None else int(raw_qty)
        if qty <= 0:
            continue
        # Preserve silverfin & dewcap_milk while prepping dungeon HP meals (< dungeon_min_hp_meals)
        if dungeon_prep_protect and cur_chowder < dungeon_meals_req and def_id in ("silverfin", "dewcap_milk"):
            continue
        keep_n = int(keeps.get(def_id, 0))
        if def_id == "silverfin_chowder" and dungeon_prep_protect:
            keep_n = max(keep_n, dungeon_meals_req)
        usable = qty - keep_n
        if key_item:
            usable = qty - max(2, keep_n)
            if usable < 1:
                continue
            lot = 1
        elif item_type == "card":
            if usable < 1:
                continue
            lot = 1
        else:
            lot = choose_lot(usable, def_id)
        if lot <= 0 or usable < lot or lot > qty:
            continue
        unit_min = unit_min_price(def_id, item_def, level)
        min_total = max(1, int(math.ceil(unit_min * lot)))
        seen_item_ids.add(inst_id)
        out.append(ListingCandidate(
            item_id=inst_id,
            definition_id=def_id,
            quantity=lot,
            category="key" if key_item else item_type,
            rarity=str(item.get("rarity") or item_def.get("rarity") or "common"),
            min_total=min_total,
            reason=f"lot_{lot}_of_{qty}_keep_{keep_n}",
        ))
    out.sort(key=lambda c: (c.min_total, c.quantity), reverse=True)
    return out


_MEAL_CRAFT_INGREDIENTS = frozenset({"silverfin", "dewcap_milk", "moss_fibre"})
_PROTECTED_OVERFLOW_RARITIES = frozenset({"epic", "legendary", "mythic"})
_RARITY_DEPOSIT_ORDER = {"common": 0, "uncommon": 1, "rare": 2}


def select_bank_overflow_candidates(
    char: dict[str, Any],
    catalog_items: dict[str, Any],
    policy: Any,
    *,
    reserved_defs: Optional[set[str]] = None,
    active_listing_item_ids: Optional[set[str]] = None,
    craft_reserved_defs: Optional[set[str]] = None,
    bank_qty_by_def: Optional[dict[str, int]] = None,
) -> list[BankOverflowCandidate]:
    """Pick safe, non-essential resource stacks to deposit into shared Account Bank when bag is full.

    Strict guardrails (never selected):
    - equipped, bound (instance or catalog), favorite, card-inserted, mount/pet
    - Boss Cards / NEVER_SELL_DEFS / active or return quest reserved defs (`is_never_sell`)
    - items currently referenced by active Market listings (`active_listing_item_ids`)
    - items reserved for imminent craft (`craft_reserved_defs`) or healing/reserve keep items
    - any equipment, card, dungeon/vault key, consumable/meal, `memory_dust`, or epic+ precious item
    - stacks that cannot fit completely into Bank without exceeding stack cap (would not free a slot)

    Prioritizes stacks that merge into an existing Bank stack (0 new Bank slots), then small
    non-listable common resource clutter before uncommon/rare or larger stacks.
    """
    out: list[BankOverflowCandidate] = []
    keeps = set((getattr(policy, "market_reserve_keep_items", {}) or {}).keys())
    stack_cap = max(1, int(getattr(policy, "memory_dust_cap", 999) or 999))
    seen_item_ids: set[str] = set()
    active_ids = {str(x) for x in (active_listing_item_ids or ()) if str(x).strip()}
    craft_res = {str(x) for x in (craft_reserved_defs or ()) if str(x).strip()}
    bank_map = bank_qty_by_def if isinstance(bank_qty_by_def, dict) else {}

    for item in char.get("inventory") or []:
        if not isinstance(item, dict):
            continue
        inst_id = str(item.get("id") or "").strip()
        if not inst_id or inst_id in seen_item_ids:
            continue
        if inst_id in active_ids:
            continue
        if item.get("equipped"):
            continue
        def_id = str(item.get("definitionId") or item.get("itemId") or "").strip()
        if not def_id:
            continue
        item_def = catalog_items.get(def_id) or {}
        if is_never_sell(item, item_def, reserved_defs=reserved_defs):
            continue
        if def_id in craft_res or def_id in keeps or def_id == "memory_dust":
            continue
        item_type = str(item_def.get("type") or "").lower()
        # Never move equipment, cards, keys, consumables/meals, or unknown types via overflow
        if (
            bool(item.get("slot") or item_def.get("slot"))
            or str(item.get("kind") or "").lower() == "equipment"
            or item_type != "resource"
        ):
            continue
        if is_key_item(def_id, item_def) or def_id.lower().endswith("_card"):
            continue
        rarity = str(item.get("rarity") or item_def.get("rarity") or "common").lower()
        if rarity in _PROTECTED_OVERFLOW_RARITIES:
            continue
        raw_qty = item.get("quantity")
        qty = 1 if raw_qty is None else int(raw_qty)
        if qty <= 0 or qty > stack_cap:
            continue

        existing_bank_qty = max(0, int(bank_map.get(def_id, 0) or 0))
        if existing_bank_qty > 0:
            if existing_bank_qty + qty > stack_cap:
                # Partial deposit would not free a bag slot; skip safely.
                continue
            merges = True
            reason = f"merge_existing_{existing_bank_qty}+{qty}"
        else:
            merges = False
            reason = f"resource_{rarity}_qty_{qty}"

        seen_item_ids.add(inst_id)
        out.append(BankOverflowCandidate(
            item_id=inst_id,
            definition_id=def_id,
            quantity=qty,
            rarity=rarity,
            merges_existing=merges,
            reason=reason,
        ))

    out.sort(key=lambda c: (
        0 if c.merges_existing else 1,
        0 if c.quantity < 10 else 1,
        1 if c.definition_id in _MEAL_CRAFT_INGREDIENTS else 0,
        _RARITY_DEPOSIT_ORDER.get(c.rarity, 3),
        c.quantity,
        c.definition_id,
        c.item_id,
    ))
    return out


def active_quest_reserved_defs(
    quest_progress: Any,
    catalog_quests: dict[str, Any],
    catalog_recipes: Optional[dict[str, Any]] = None,
) -> set[str]:
    """Item definition ids needed by active/return quests, including craft recipe ingredients."""
    reserved: set[str] = set()
    entries = quest_progress or []
    if isinstance(entries, dict):
        entries = [[k, v[0], v[1] if len(v) > 1 else 0] if isinstance(v, (list, tuple)) else [k, v, 0] for k, v in entries.items()]

    # Build resultItemId/recipeId -> recipe lookup when catalog_recipes is provided
    recipes_by_target: dict[str, list[dict[str, Any]]] = {}
    if isinstance(catalog_recipes, dict):
        for rid, rec in catalog_recipes.items():
            if not isinstance(rec, dict):
                continue
            recipes_by_target.setdefault(str(rid), []).append(rec)
            res_id = rec.get("resultItemId") or rec.get("outputItemId")
            if res_id:
                recipes_by_target.setdefault(str(res_id), []).append(rec)

    def _reserve_recipe_inputs(target_id: str, visited: set[str]) -> None:
        if target_id in visited:
            return
        visited.add(target_id)
        for rec in recipes_by_target.get(target_id) or []:
            for ing in rec.get("ingredients") or []:
                ing_id = ing.get("itemId") or ing.get("definitionId") if isinstance(ing, dict) else None
                if ing_id:
                    ing_str = str(ing_id)
                    reserved.add(ing_str)
                    _reserve_recipe_inputs(ing_str, visited)

    for entry in entries:
        if not isinstance(entry, (list, tuple)) or len(entry) < 2:
            continue
        quest_id = str(entry[0])
        state = str(entry[1]).lower()
        if state not in ("active", "return"):
            continue
        quest = catalog_quests.get(quest_id) or {}
        for obj in quest.get("objectives") or []:
            okind = str(obj.get("kind", "")).lower()
            if okind in ("harvest", "craft", "collect"):
                target = obj.get("target")
                if target:
                    tgt = str(target)
                    reserved.add(tgt)
                    if okind == "craft" and recipes_by_target:
                        _reserve_recipe_inputs(tgt, set())
    return reserved


def has_structured_recovery_items(recoveries: Any) -> bool:
    """Return True when recovery entries carry structured `item` metadata with definitionId."""
    if not isinstance(recoveries, list) or not recoveries:
        return False
    for r in recoveries:
        if not isinstance(r, dict):
            continue
        it = r.get("item")
        if isinstance(it, dict) and (it.get("definitionId") or it.get("itemId")):
            return True
    return False


def plan_selective_recoveries(
    recoveries: list[dict[str, Any]],
    char: dict[str, Any],
    catalog_items: dict[str, Any],
    policy: Any,
    *,
    bag_used: int,
    bag_cap: int,
    bank_qty_by_def: Optional[dict[str, int]] = None,
    price_cache: Optional[dict[str, Any]] = None,
    max_claims: Optional[int] = None,
) -> dict[str, Any]:
    """Plan selective recovery claims that never destroy backpack reserve slots with illiquid clutter.

    Priority tiers:
    1. `merges_bag`: stackable item whose definition already exists in backpack (0 new bag slots!).
    2. `merges_bank`: stackable item whose definition already exists in Account Bank (uses 1 temp bag
       slot while claiming the whole def group, then immediately deposits into Bank for 0 net bag/bank slots!).
    3. `actionable_liquid`: equipment/card/key or stackable with real market liquidity (`volume >= 1`),
       claimed while keeping `>= keep_free` bag slots (or 1 temp slot if recyclable equipment with free>=2).
    4. `illiquid_new_slot`: everything else — ONLY claimed when projected free bag slots stay `>= keep_free`.
    """
    keep_free = max(0, int(getattr(policy, "bag_recoveries_keep_free_slots", 2)))
    stack_cap = max(1, int(getattr(policy, "memory_dust_cap", 999) or 999))
    limit = max(1, int(
        max_claims
        if max_claims is not None
        else getattr(policy, "market_recoveries_max_claims_per_trip", 25)
    ))
    free_slots = max(0, int(bag_cap) - int(bag_used))
    bank_map = bank_qty_by_def if isinstance(bank_qty_by_def, dict) else {}
    pcache = price_cache if isinstance(price_cache, dict) else {}

    # Current unequipped stack quantities in bag (for zero-slot merges)
    bag_qty_by_def: dict[str, int] = {}
    for item in char.get("inventory") or []:
        if not isinstance(item, dict) or item.get("equipped"):
            continue
        did = str(item.get("definitionId") or item.get("itemId") or "").strip()
        if not did:
            continue
        idef = catalog_items.get(did) or {}
        itype = str(idef.get("type") or "").lower()
        if itype in ("resource", "consumable") and not (item.get("slot") or idef.get("slot")):
            q = item.get("quantity")
            bag_qty_by_def[did] = bag_qty_by_def.get(did, 0) + (1 if q is None else int(q))

    # Group recovery entries by (def_id, stackable) so 12 warm_resin entries count as 1 slot total!
    stack_groups: dict[str, list[tuple[str, int]]] = {}
    single_entries: list[tuple[str, str, int, str]] = []  # (rec_id, def_id, qty, item_type)

    for r in recoveries or []:
        if not isinstance(r, dict):
            continue
        rid = str(r.get("id") or "").strip()
        if not rid:
            continue
        it = r.get("item") if isinstance(r.get("item"), dict) else {}
        did = str(it.get("definitionId") or it.get("itemId") or r.get("definitionId") or "").strip()
        if not did:
            continue
        idef = catalog_items.get(did) or {}
        itype = str(idef.get("type") or it.get("kind") or "").lower()
        is_equip = itype == "equipment" or bool(it.get("slot") or idef.get("slot"))
        is_nonstack_key = itype == "key"
        is_card = itype == "card" or did.lower().endswith("_card")
        qty = max(1, int(it.get("quantity") if it.get("quantity") is not None else (r.get("quantity") or 1)))
        if not is_equip and not is_nonstack_key and not is_card and itype in ("resource", "consumable"):
            stack_groups.setdefault(did, []).append((rid, qty))
        else:
            single_entries.append((rid, did, qty, "equipment" if is_equip else (itype or "other")))

    def _is_def_liquid(did: str) -> bool:
        ent = pcache.get(did)
        if not isinstance(ent, dict):
            return False
        p = ent.get("prices") if isinstance(ent.get("prices"), dict) else ent
        return isinstance(p, dict) and int(p.get("volume") or 0) >= 1 and has_real_liquidity(p, min_volume=1)

    claim_ids: list[str] = []
    bank_merge_defs: set[str] = set()
    claimed_tiers: dict[str, int] = {"merges_bag": 0, "merges_bank": 0, "actionable_liquid": 0, "illiquid_new_slot": 0}
    projected_free = free_slots
    total_valid = sum(len(v) for v in stack_groups.values()) + len(single_entries)

    # Tier 1: merges_bag (0 new bag slots!) — allowed even at free_slots == 0 when stack fits <= 999
    for did in sorted(stack_groups.keys()):
        if did not in bag_qty_by_def:
            continue
        cur_q = bag_qty_by_def[did]
        kept: list[tuple[str, int]] = []
        for rid, qty in stack_groups[did]:
            if len(claim_ids) < limit and cur_q + qty <= stack_cap:
                claim_ids.append(rid)
                cur_q += qty
                bag_qty_by_def[did] = cur_q
                claimed_tiers["merges_bag"] += 1
            else:
                kept.append((rid, qty))
        if kept:
            stack_groups[did] = kept
        else:
            stack_groups.pop(did, None)

    # Tier 2: merges_bank (uses 1 temp bag slot per def, then immediately bank-merged for 0 net slots!)
    # Prioritize largest group count first so 1 temp bag slot clears maximum recoveries (e.g. 12x warm_resin).
    bank_merge_cands = [
        did for did in stack_groups.keys()
        if int(bank_map.get(did, 0) or 0) > 0
        and not is_key_item(did, catalog_items.get(did))
        and did != "memory_dust"
        and str((catalog_items.get(did) or {}).get("type") or "").lower() == "resource"
    ]
    bank_merge_cands.sort(key=lambda d: (-len(stack_groups[d]), d))
    temp_bank_slots_used = 0
    for did in bank_merge_cands:
        if len(claim_ids) >= limit:
            break
        # Need at least 1 free bag slot to hold the temporary stack before depositing to Bank
        if projected_free <= 0:
            break
        # Cap temporary slots used by bank-merge batches so we never overflow bag mid-batch
        if temp_bank_slots_used >= max(1, free_slots):
            break
        bqty = int(bank_map.get(did, 0) or 0)
        taken_any = False
        cur_add = 0
        kept = []
        for rid, qty in stack_groups[did]:
            if len(claim_ids) < limit and bqty + cur_add + qty <= stack_cap and cur_add + qty <= stack_cap:
                claim_ids.append(rid)
                cur_add += qty
                taken_any = True
                claimed_tiers["merges_bank"] += 1
            else:
                kept.append((rid, qty))
        if taken_any:
            bank_merge_defs.add(did)
            projected_free -= 1
            temp_bank_slots_used += 1
            if kept:
                stack_groups[did] = kept
            else:
                stack_groups.pop(did, None)

    # Note: after Tier 2 items are bank-merged, their temporary bag slots will be freed,
    # so for Tier 3/4 we conservatively use `projected_free` (actual slots free right now before bank-merge).

    # Tier 3: actionable_liquid (equipment / keys / cards / liquid stackables) — protect `keep_free` reserve!
    for rid, did, qty, kind in single_entries:
        if len(claim_ids) >= limit:
            break
        if projected_free <= keep_free:
            break
        claim_ids.append(rid)
        projected_free -= 1
        claimed_tiers["actionable_liquid"] += 1

    liquid_stack_defs = sorted(
        [d for d in stack_groups.keys() if _is_def_liquid(d)],
        key=lambda d: (-len(stack_groups[d]), d),
    )
    for did in liquid_stack_defs:
        if len(claim_ids) >= limit or projected_free <= keep_free:
            break
        cur_add = 0
        taken_any = False
        kept = []
        for rid, qty in stack_groups[did]:
            if len(claim_ids) < limit and cur_add + qty <= stack_cap:
                claim_ids.append(rid)
                cur_add += qty
                taken_any = True
                claimed_tiers["actionable_liquid"] += 1
            else:
                kept.append((rid, qty))
        if taken_any:
            projected_free -= 1
            if kept:
                stack_groups[did] = kept
            else:
                stack_groups.pop(did, None)

    # Tier 4: illiquid_new_slot — ONLY while projected_free > keep_free (strictly keeps >= keep_free slots free!)
    remaining_defs = sorted(stack_groups.keys(), key=lambda d: (-len(stack_groups[d]), d))
    for did in remaining_defs:
        if len(claim_ids) >= limit or projected_free <= keep_free:
            break
        cur_add = 0
        taken_any = False
        for rid, qty in stack_groups[did]:
            if len(claim_ids) < limit and cur_add + qty <= stack_cap:
                claim_ids.append(rid)
                cur_add += qty
                taken_any = True
                claimed_tiers["illiquid_new_slot"] += 1
        if taken_any:
            projected_free -= 1

    deferred = max(0, total_valid - len(claim_ids))
    if free_slots == 0 and not claim_ids:
        deferred_reason = "bag_full"
    elif deferred > 0:
        deferred_reason = "bag_reserve_protected" if free_slots > 0 else "bag_full"
    else:
        deferred_reason = ""

    return {
        "claim_ids": claim_ids,
        "bank_merge_defs": bank_merge_defs,
        "claimed_tiers": claimed_tiers,
        "deferred_count": deferred,
        "deferred_reason": deferred_reason,
        "projected_free_after_claims": max(0, projected_free),
    }


def select_bank_consolidation_withdrawals(
    char: dict[str, Any],
    bank_items: list[dict[str, Any]],
    catalog_items: dict[str, Any],
    policy: Any,
    *,
    bag_used: int,
    bag_cap: int,
    price_cache: Optional[dict[str, Any]] = None,
    active_counts_by_def: Optional[dict[str, int]] = None,
    max_withdrawals: int = 3,
) -> list[dict[str, Any]]:
    """When Account Bank is tight/full, pick safe resource stacks to withdraw into a non-full character's bag.

    Two safe, non-ping-pong modes:
    - `merge_into_bag`: resource already exists in character's bag (0 new bag slots!) and bag has >= min_free_bag
      slots (so character won't immediately deposit it back), withdrawing the FULL bank stack to free 1 Bank slot.
    - `liquid_sell`: character has >= min_free_bag + 1 slots (keeps >= 2 free after withdraw) and bank holds a
      sellable lot (10/100) of a liquid resource (`volume >= 1`, est total >= min_listing_total) under per-def cap.

    Strict guardrails: never withdraws keys, cards, Boss Cards, equipment, `memory_dust`, epic+, or bound items.
    """
    free_bag = max(0, int(bag_cap) - int(bag_used))
    min_free = max(2, int(getattr(policy, "bag_bank_consolidate_min_free_bag", 2)))
    if free_bag < min_free:
        return []
    stack_cap = max(1, int(getattr(policy, "memory_dust_cap", 999) or 999))
    max_per_def = max(1, int(getattr(policy, "market_max_active_per_def", 2) or 2))
    min_total = int(getattr(policy, "market_min_listing_total_gold", 20) or 20)
    pcache = price_cache if isinstance(price_cache, dict) else {}
    active_map = active_counts_by_def if isinstance(active_counts_by_def, dict) else {}
    keeps = set((getattr(policy, "market_reserve_keep_items", {}) or {}).keys())

    bag_qty_by_def: dict[str, int] = {}
    for item in char.get("inventory") or []:
        if not isinstance(item, dict) or item.get("equipped"):
            continue
        did = str(item.get("definitionId") or item.get("itemId") or "").strip()
        if did:
            q = item.get("quantity")
            bag_qty_by_def[did] = bag_qty_by_def.get(did, 0) + (1 if q is None else int(q))

    merge_cands: list[dict[str, Any]] = []
    liquid_cands: list[dict[str, Any]] = []
    seen_defs: set[str] = set()

    for bi in bank_items or []:
        if not isinstance(bi, dict):
            continue
        inst_id = str(bi.get("id") or bi.get("itemId") or "").strip()
        nested_def = bi.get("definition") if isinstance(bi.get("definition"), dict) else {}
        did = str(bi.get("definitionId") or nested_def.get("id") or "").strip()
        if not inst_id or not did or did in seen_defs:
            continue
        idef = catalog_items.get(did) or {}
        if is_never_sell(bi, idef):
            continue
        if is_key_item(did, idef) or did == "memory_dust" or did in keeps or did.lower().endswith("_card"):
            continue
        itype = str(idef.get("type") or "").lower()
        if itype != "resource" or bool(bi.get("slot") or idef.get("slot")):
            continue
        rarity = str(bi.get("rarity") or idef.get("rarity") or "common").lower()
        if rarity in _PROTECTED_OVERFLOW_RARITIES:
            continue
        bqty = int(bi.get("quantity") if bi.get("quantity") is not None else 1)
        if bqty <= 0:
            continue

        # Mode A: zero-bag-slot merge of the entire Bank stack -> frees 1 full Bank slot!
        if did in bag_qty_by_def and (bag_qty_by_def[did] + bqty) <= stack_cap:
            seen_defs.add(did)
            merge_cands.append({
                "item_id": inst_id,
                "def_id": did,
                "quantity": bqty,
                "mode": "merge_into_bag",
                "frees_bank_slot": True,
                "uses_bag_slot": False,
            })
            continue

        # Mode B: liquid sellable lot when character has >= min_free + 1 free bag slots
        if free_bag >= min_free + 1 and int(active_map.get(did, 0) or 0) < max_per_def:
            lot = choose_lot(bqty, did)
            if lot <= 0:
                continue
            ent = pcache.get(did)
            p = (ent.get("prices") if isinstance(ent.get("prices"), dict) else ent) if isinstance(ent, dict) else None
            if not isinstance(p, dict) or not has_real_liquidity(p, min_volume=1):
                continue
            unit_est = _pos_float(p.get("week")) or _pos_float(p.get("lowest"))
            if unit_est is None or (unit_est * lot) < min_total:
                continue
            # Prefer full-stack withdraw when bqty == lot (also frees 1 Bank slot!), else withdraw exact lot
            w_qty = bqty if bqty == lot else lot
            seen_defs.add(did)
            liquid_cands.append({
                "item_id": inst_id,
                "def_id": did,
                "quantity": w_qty,
                "mode": "liquid_sell",
                "frees_bank_slot": (w_qty >= bqty),
                "uses_bag_slot": True,
                "est_gold": int(round(unit_est * lot)),
            })

    merge_cands.sort(key=lambda x: (x["quantity"], x["def_id"]))
    liquid_cands.sort(key=lambda x: (0 if x["frees_bank_slot"] else 1, -x["est_gold"], x["def_id"]))

    selected: list[dict[str, Any]] = []
    rem_bag_for_new = max(0, free_bag - min_free)
    for c in merge_cands:
        if len(selected) >= max_withdrawals:
            break
        selected.append(c)
    for c in liquid_cands:
        if len(selected) >= max_withdrawals or rem_bag_for_new <= 0:
            break
        selected.append(c)
        rem_bag_for_new -= 1
    return selected
