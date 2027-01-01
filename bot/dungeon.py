"""Phase 1F / V2.2: Dungeon/Boss gating & combat-prep rules (pure, testable)."""
from __future__ import annotations

import math
from typing import Any, Optional

HP_MEAL_IDS = (
    "silverfin_chowder",
    "glazed_ember_eel",
    "restorative_glass_carp",
)
ENERGY_MEAL_IDS = (
    "silverfin_broth",
    "moss_tea",
    "ember_eel_skewer",
    "resinheart_stew",
    "glass_carp_supper",
    "lantern_feast",
)

ROOTGLASS_ESTIMATED_RUN_GOLD = 180
DUNGEON_MIN_HP_RATIO = 0.98
TOWN_DEFAULT_HP_TOPUP_RATIO = 0.95
FOUNTAIN_DEFAULT_STOP_RATIO = 0.96
FOUNTAIN_DUNGEON_STOP_RATIO = 1.0


def dungeon_min_hp(max_hp: int) -> int:
    """Exact HP threshold required by dungeon_can_enter (shared with town/Fountain prep)."""
    mhp = max(1, int(max_hp))
    return int(mhp * DUNGEON_MIN_HP_RATIO)


def town_hp_topup_threshold(max_hp: int, *, dungeon_prep: bool = False) -> int:
    """HP threshold below which town hub triggers Fountain heal."""
    mhp = max(1, int(max_hp))
    if dungeon_prep:
        return dungeon_min_hp(mhp)
    return int(mhp * TOWN_DEFAULT_HP_TOPUP_RATIO)


def fountain_stop_hp(max_hp: int, *, dungeon_prep: bool = False) -> int:
    """Target HP at which Fountain heal finishes (100% during dungeon prep so >=98% gate passes)."""
    mhp = max(1, int(max_hp))
    if dungeon_prep:
        return max(dungeon_min_hp(mhp), int(mhp * FOUNTAIN_DUNGEON_STOP_RATIO))
    return int(mhp * FOUNTAIN_DEFAULT_STOP_RATIO)


def item_def_id(item: Any) -> str:
    """Extract canonical item definition ID from an inventory or Bank item dict."""
    if not isinstance(item, dict):
        return ""
    did = item.get("definitionId")
    if did:
        return str(did).strip()
    defn = item.get("definition")
    if isinstance(defn, dict) and defn.get("id"):
        return str(defn["id"]).strip()
    iid = item.get("itemId")
    if iid:
        return str(iid).strip()
    return ""


def item_instance_id(item: Any) -> str:
    """Extract item instance ID required by POST /v1/inventory/moves."""
    if not isinstance(item, dict):
        return ""
    inst = item.get("id")
    if inst:
        return str(inst).strip()
    if item.get("definitionId") or (isinstance(item.get("definition"), dict) and item["definition"].get("id")):
        alt = item.get("itemId")
        if alt:
            return str(alt).strip()
    return ""


def extract_bank_items(bank: Any) -> list[dict[str, Any]]:
    """Normalize a GET /v1/bank response (or raw items list) to a list of item dicts."""
    if isinstance(bank, list):
        return [it for it in bank if isinstance(it, dict)]
    if isinstance(bank, dict):
        raw = bank.get("items")
        if isinstance(raw, list):
            return [it for it in raw if isinstance(it, dict)]
        if isinstance(raw, dict):
            return [it for it in raw.values() if isinstance(it, dict)]
    return []


def find_bank_key_item(bank: Any, keys: tuple[str, ...]) -> Optional[dict[str, Any]]:
    """Find a matching dungeon key in Bank items (honoring `keys` priority order)."""
    key_order = [str(k).strip() for k in (keys or ()) if str(k).strip()]
    if not key_order:
        return None
    bank_items = extract_bank_items(bank)
    for wanted in key_order:
        for item in bank_items:
            if item.get("equipped"):
                continue
            if item_def_id(item) != wanted:
                continue
            raw_qty = item.get("quantity")
            qty = 1 if raw_qty is None else int(raw_qty)
            if qty <= 0:
                continue
            return {
                "item_id": item_instance_id(item),
                "definition_id": wanted,
                "quantity": qty,
            }
    return None


def has_dungeon_key(
    char: dict[str, Any],
    keys: tuple[str, ...],
    bank: Any = None,
) -> tuple[bool, bool]:
    """Return `(has_in_inventory, has_in_bank)` for the given dungeon key definitions."""
    in_inv = count_items(char.get("inventory"), keys) > 0
    if in_inv:
        return True, False
    in_bank = find_bank_key_item(bank, keys) is not None
    return False, in_bank


def count_items(inv: Any, ids: tuple[str, ...]) -> int:
    total = 0
    for item in inv or []:
        did = item_def_id(item)
        if did in ids:
            qty = item.get("quantity")
            total += int(qty if qty is not None else 1)
    return total


def equipped_slots_count(char: dict[str, Any]) -> int:
    return sum(
        1 for item in (char.get("inventory") or [])
        if item.get("equipped") and (item.get("slot") or "")
    )


def dungeon_can_enter(
    dungeon: dict[str, Any],
    char: dict[str, Any],
    policy: Any,
    *,
    first_story: bool = True,
    party_size: int = 1,
    session_remaining_s: Optional[float] = None,
    key_price: Optional[float] = None,
    estimated_run_gold: int = ROOTGLASS_ESTIMATED_RUN_GOLD,
    level_bump: int = 0,
) -> tuple[bool, str]:
    """ALL gates must pass before spending a dungeon key."""
    if not bool(getattr(policy, "enable_dungeon_farm", True)):
        return False, "dungeon_farm_disabled"
    solo_allowed = bool(dungeon.get("soloAllowed", False))
    level = int(char.get("level") or 1)
    bump = max(0, int(level_bump or 0))
    if not solo_allowed:
        if party_size < 3:
            return False, "solo_not_allowed"
        if level < int(dungeon.get("soloMinLevel") or 28) + bump:
            return False, "party_level_too_low"
    else:
        base_min = int(dungeon.get("soloStoryMinLevel") or 14) if first_story else int(dungeon.get("soloMinLevel") or 15)
        if level < base_min + bump:
            return False, "level_too_low"
        min_max_hp = int(dungeon.get("minMaxHp") or 0)
        if bump > 0:
            retry_min_hp = int(getattr(policy, "dungeon_retry_min_max_hp", 0) or 0)
            min_max_hp = max(min_max_hp, retry_min_hp)
        if min_max_hp > 0:
            max_hp = int(char.get("maxHp") or (char.get("derivedStats") or {}).get("maxHp") or 0)
            if max_hp < min_max_hp:
                return False, "max_hp_too_low"
        if equipped_slots_count(char) < 4:
            return False, "gear_slots_too_few"
        if key_price is not None and not first_story:
            if float(key_price) * 0.99 > float(estimated_run_gold):
                return False, "key_more_valuable_than_run"
    max_hp = int(char.get("maxHp") or (char.get("derivedStats") or {}).get("maxHp") or 1)
    hp = int(char.get("hp") or 0)
    if hp < dungeon_min_hp(max_hp):
        return False, "hp_not_full"
    if int(char.get("energy") or 0) < int(getattr(policy, "dungeon_min_energy", 400)):
        return False, "energy_too_low"
    meals = count_items(char.get("inventory"), HP_MEAL_IDS)
    if meals < int(getattr(policy, "dungeon_min_hp_meals", 14)):
        return False, "not_enough_hp_meals"
    if session_remaining_s is not None and float(session_remaining_s) < float(getattr(policy, "dungeon_min_session_minutes", 15)) * 60.0:
        return False, "session_time_too_short"
    return True, "ok"


def should_emergency_leave(
    hp: int, max_hp: int, hp_meals: int, *, threshold: float = 0.75
) -> bool:
    """Leave dungeon (0 Energy cost) instead of risking a defeat inside."""
    if max_hp <= 0 or hp <= 0:
        return True
    if hp_meals <= 0 and (hp / max_hp) < float(threshold):
        return True
    return False


def target_priority_order(encounter_types: list[str]) -> list[str]:
    """Boss room target priority: healers/escorts first, boss last."""
    escorts = [t for t in encounter_types if t not in ("broodmother_vitralis", "amberheart_matron", "crownless_stag")]
    bosses = [t for t in encounter_types if t in ("broodmother_vitralis", "amberheart_matron", "crownless_stag")]
    # dewcap heals every 3 turns -> top priority; glasswing_nibbler hit-and-run next
    escorts.sort(key=lambda t: (0 if t == "dewcap" else (1 if t == "glasswing_nibbler" else 2), t))
    return escorts + bosses


def _rank_scaled_base(base_damage: int, rank: int) -> int:
    r = max(1, min(5, int(rank or 1)))
    return int(round(base_damage * (1.0 + (r - 1) * 0.2)))


def choose_dungeon_element(
    dungeon_id: str,
    dungeon: dict[str, Any],
    char: dict[str, Any],
    *,
    fallback_element: str = "air",
) -> str:
    """Select optimal mono-element for a dungeon based on actual spell ranks, gear, and boss mechanics.

    For Rootglass (`broodmother_vitralis`) on Farstrider:
    - Destroying an adjacent 12-HP Glass Egg (0% res) cracks Vitralis's carapace until her next turn,
      removing both her 40% Refraction damage reduction AND her 25% Air resistance (while Earth res
      stays 10%).
    - When `farstrider_fleet_arrow` is Rank >= 4 and can 1-shot a 12-HP egg for 2 AP, an Air build
      spends all 6 AP cleanly (2 AP pop egg + 4 AP 2x Fleet Arrow on 0%-res cracked boss) and shreds
      RB-04 `old_wickroot` (-15% Air res vs +25% Earth res).
    - When Air spell investment is low (e.g., Rank 1-3 or Earth spells significantly higher), falls
      back to `soloRecommendedElement` ("earth") so uninvested/Earth builds keep their advantage.
    """
    rec_elem = str((dungeon or {}).get("soloRecommendedElement") or "").strip().lower()
    fb = str(fallback_element or rec_elem or "air").strip().lower()
    if str(dungeon_id or "").strip().lower() != "rootglass":
        return rec_elem or fb
    class_id = str(char.get("classId") or "farstrider").strip().lower()
    if class_id != "farstrider":
        return rec_elem or fb

    spell_ranks = char.get("spellRanks") or {}
    fa_rank = max(1, int(spell_ranks.get("farstrider_fleet_arrow", 1)))
    tv_rank = max(1, int(spell_ranks.get("farstrider_thorn_volley", 1)))
    bp_rank = max(1, int(spell_ranks.get("farstrider_briar_pin", 1)))
    if fa_rank < 4:
        return rec_elem or fb

    attrs = char.get("attributes") or {}
    derived = char.get("derivedStats") or {}
    elem_budget = sum(int(attrs.get(k, 0)) for k in ("earth", "fire", "air", "water"))
    if elem_budget <= 0:
        level = max(1, int(char.get("level") or 1))
        elem_budget = max(16, int(round((level - 1) * 5 * 0.65)))
    gear_air = max(0, int(derived.get("air", 0)) - int(attrs.get("air", 0)))
    gear_earth = max(0, int(derived.get("earth", 0)) - int(attrs.get("earth", 0)))
    power_stat = max(0, int(derived.get("power", 0)))

    air_stat = elem_budget + gear_air
    earth_stat = elem_budget + gear_earth

    fa_base = _rank_scaled_base(8, fa_rank)
    tv_base = _rank_scaled_base(11, tv_rank)
    bp_base = _rank_scaled_base(9, bp_rank)

    # Air build on cracked Vitralis (0% Air res, 1.0x Refraction):
    air_egg_dmg = max(1, math.floor(fa_base * (100 + air_stat + power_stat) / 100.0))
    if air_egg_dmg < 12:
        return rec_elem or fb
    # 2 AP pop egg + 4 AP (2x Fleet Arrow) on 0% Air-res cracked Vitralis
    air_boss_dps = float(2 * air_egg_dmg)

    # Earth build on cracked Vitralis (10% Earth res still applies!):
    known = set(char.get("knownSpellIds") or [])
    has_mark = ("farstrider_hunters_mark" in known) or int(char.get("level") or 1) >= 17
    earth_fa_egg = max(1, math.floor(fa_base * (100 + gear_air + power_stat) / 100.0))
    tv_crk = max(1, math.floor(math.floor(tv_base * (100 + earth_stat + power_stat) / 100.0) * 0.90))
    bp_crk = max(1, math.floor(math.floor(bp_base * (100 + earth_stat + power_stat) / 100.0) * 0.90))
    if earth_fa_egg >= 12:
        # 2 AP FA egg + 3 AP TV (+ amortized Hunter's Mark every 3t: +50% on 2/3 turns -> ~1.33x)
        earth_boss_dps = float(tv_crk) * (1.33 if has_mark else 1.0)
    else:
        # Must spend 3 AP (BP or TV) on egg, leaving 3 AP for the other spell on cracked boss
        earth_boss_dps = float(max(tv_crk, bp_crk))

    if air_boss_dps >= earth_boss_dps * 1.10:
        return "air"
    return rec_elem or fb
