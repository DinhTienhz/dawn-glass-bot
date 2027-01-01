"""Phase 1D: Craft arbitrage decisions (opportunity-cost based, no auto-buy).

Pure functions for unit-testing. Bot handles REST calls/workshop movement.
"""
from __future__ import annotations

import math
from typing import Any, Callable, Optional

from . import market as market_rules

GetPrices = Callable[[str], Optional[dict[str, Any]]]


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


def is_liquid(prices: Optional[dict[str, Any]]) -> bool:
    """A market with both lowest & week null/non-positive, or volume<=0 & week null/non-positive, is illiquid."""
    if not isinstance(prices, dict):
        return False
    lowest = _pos_float(prices.get("lowest"))
    week = _pos_float(prices.get("week"))
    volume = int(prices.get("volume") or 0)
    if lowest is None and week is None:
        return False
    if volume <= 0 and week is None:
        return False
    return True


def market_unit_price(prices: Optional[dict[str, Any]]) -> Optional[float]:
    if not isinstance(prices, dict):
        return None
    vals = [v for v in (_pos_float(prices.get("lowest")), _pos_float(prices.get("week"))) if v is not None]
    if not vals:
        return None
    return min(vals)


def effective_unit_value(
    item_id: str,
    catalog: Any,
    get_prices: GetPrices,
    fallback_unit_price: Callable[[str], float],
    *,
    depth: int = 0,
    _seen: Optional[set[str]] = None,
) -> float:
    """Opportunity cost of one owned unit: liquid market sell price, else recursive craft raw cost."""
    seen = _seen if _seen is not None else set()
    if depth > 4 or item_id in seen:
        return float(fallback_unit_price(item_id))
    seen = set(seen) | {item_id}
    prices = get_prices(item_id)
    mkt = market_unit_price(prices)
    # If the item has a liquid market price, selling it directly is the true opportunity cost
    # of consuming an already-owned unit (prevents turning a liquid 50g intermediate into a 40g output).
    if mkt is not None and is_liquid(prices):
        return mkt
    recipe = catalog.recipe_for_item(item_id)
    raw_cost: Optional[float] = None
    if recipe:
        gold_cost = float(recipe.get("goldCost") or 0)
        ing_cost = 0.0
        for ing in recipe.get("ingredients") or []:
            iid = str(ing.get("itemId") or "")
            qty = float(ing.get("quantity") or 1)
            ing_cost += qty * effective_unit_value(
                iid, catalog, get_prices, fallback_unit_price,
                depth=depth + 1, _seen=seen,
            )
        out_qty = max(1, int(recipe.get("resultQuantity") or 1))
        raw_cost = (ing_cost + gold_cost) / out_qty
    if raw_cost is not None:
        return raw_cost
    fb = float(fallback_unit_price(item_id))
    if mkt is not None:
        return max(mkt, fb)
    return fb


def can_pay_craft_fee(
    char_gold: int, fee_gold: int, session_spent: int, policy: Any
) -> tuple[bool, str]:
    if int(fee_gold) <= 0:
        return True, ""
    keep = int(getattr(policy, "keep_pocket_gold", 60))
    if int(char_gold) - int(fee_gold) < keep:
        return False, "gold_below_keep_pocket"
    if int(session_spent) + int(fee_gold) > int(getattr(policy, "craft_max_gold_fee_per_session", 120)):
        return False, "session_gold_fee_cap"
    return True, ""


def batch_quantity_for(result_item_type: str, policy: Any) -> int:
    if str(result_item_type).lower() == "consumable":
        return max(1, min(int(getattr(policy, "craft_max_batch_consumable", 10)), 100))
    return 1


def required_chowder_meals(policy: Any) -> int:
    """Minimum silverfin_chowder stock required before silverfin may be used in other recipes."""
    if bool(getattr(policy, "enable_dungeon_farm", True)):
        return max(5, int(getattr(policy, "dungeon_min_hp_meals", 14) or 14))
    return 5


def recipe_uses_ingredient(recipe: dict[str, Any], item_id: str) -> bool:
    for ing in recipe.get("ingredients") or []:
        if isinstance(ing, dict) and str(ing.get("itemId") or "") == item_id:
            return True
    return False


def silverfin_protected_for_chowder(
    recipe: dict[str, Any],
    inv_counts: dict[str, int],
    policy: Any,
) -> bool:
    """Block spending silverfin on broth or other recipes while silverfin_chowder < dungeon_min_hp_meals."""
    rid = str(recipe.get("id") or "")
    out_id = str(recipe.get("resultItemId") or rid)
    if rid == "silverfin_chowder" or out_id == "silverfin_chowder":
        return False
    if not recipe_uses_ingredient(recipe, "silverfin"):
        return False
    return int(inv_counts.get("silverfin_chowder", 0)) < required_chowder_meals(policy)


def evaluate_arbitrage(
    recipe: dict[str, Any],
    char: dict[str, Any],
    inv_counts: dict[str, int],
    listings_by_def: dict[str, int],
    catalog: Any,
    engine: Any,
    policy: Any,
    get_prices: GetPrices,
    *,
    level: Optional[int] = None,
    reserved_defs: Optional[set[str]] = None,
) -> Optional[dict[str, Any]]:
    """Return a craft-arbitrage candidate dict, or None if unsafe/unprofitable."""
    out_id = str(recipe.get("resultItemId") or "")
    out_def = (catalog.items or {}).get(out_id) or {}
    out_type = str(out_def.get("type") or "").lower()
    is_key = market_rules.is_key_item(out_id, out_def)
    if out_type not in ("consumable", "key", "resource") and not is_key:
        return None
    prof = str(recipe.get("professionId") or "")
    req = int(recipe.get("requiredLevel") or 1)
    if catalog.profession_level(char, prof) < req:
        return None
    ingredients = recipe.get("ingredients") or []
    if not ingredients:
        return None
    if reserved_defs:
        for ing in ingredients:
            if str(ing.get("itemId") or "") in reserved_defs:
                return None
    if silverfin_protected_for_chowder(recipe, inv_counts, policy):
        return None
    out_prices = get_prices(out_id)
    if not is_liquid(out_prices):
        return None
    # Strict liquidity guardrail: never craft arbitrage into a zero-volume market
    if int((out_prices or {}).get("volume") or 0) <= 0:
        return None
    sell_unit = market_unit_price(out_prices)
    if sell_unit is None:
        return None
    batch = batch_quantity_for(out_type, policy)
    max_craftable = None
    for ing in ingredients:
        iid = str(ing.get("itemId") or "")
        q = int(ing.get("quantity") or 1)
        have = int(inv_counts.get(iid, 0))
        n = have // max(1, q)
        max_craftable = n if max_craftable is None else min(max_craftable, n)
    if not max_craftable or max_craftable <= 0:
        return None
    qty = min(batch, max_craftable)
    result_qty = max(1, int(recipe.get("resultQuantity") or 1))
    # Stock cap: never craft if existing (inventory + active listings) is at/above cap or full batch doesn't fit
    stock_caps = getattr(policy, "craft_max_inventory_stock", {}) or {}
    existing = int(inv_counts.get(out_id, 0)) + int(listings_by_def.get(out_id, 0))
    if out_id in stock_caps:
        cap = int(stock_caps[out_id])
        if existing >= cap or existing + qty * result_qty > cap:
            return None
    if existing + qty * result_qty > 999:
        return None
    expected_sell = int(math.floor(sell_unit * result_qty * qty + 1e-9))
    if expected_sell <= 0:
        return None
    lvl = int(level or char.get("level") or 1)

    def _fallback(item_id: str) -> float:
        idef = (catalog.items or {}).get(item_id) or {}
        return market_rules.unit_min_price(item_id, idef, lvl)

    material_cost = 0.0
    for ing in ingredients:
        iid = str(ing.get("itemId") or "")
        need = int(ing.get("quantity") or 1) * qty
        material_cost += need * effective_unit_value(iid, catalog, get_prices, _fallback)
    material_cost_int = int(math.ceil(material_cost - 1e-9))
    craft_fee = int(recipe.get("goldCost") or 0) * qty
    ok, net_profit, margin = engine.evaluate_craft_arbitrage(
        expected_sell_price=expected_sell,
        material_cost_gold=material_cost_int,
        craft_fee_gold=craft_fee,
        min_profit_margin=float(getattr(policy, "craft_min_profit_margin", 0.15)),
    )
    if not ok or net_profit < int(getattr(policy, "craft_min_net_profit_gold", 3)):
        return None
    return {
        "recipe_id": str(recipe.get("id") or ""),
        "result_item_id": out_id,
        "profession_id": prof,
        "workshop_id": str((catalog.professions.get(prof) or {}).get("workshopId") or f"{prof}-workshop"),
        "quantity": int(qty),
        "result_quantity": result_qty,
        "expected_sell": expected_sell,
        "material_cost": material_cost_int,
        "craft_fee": craft_fee,
        "net_profit": int(net_profit),
        "margin": float(margin),
        "self_supply": False,
    }


def has_bag_space_for_craft(
    recipe: dict[str, Any],
    inv: list[dict[str, Any]],
    qty: int,
    bag_used: int,
    bag_cap: int,
    *,
    catalog_items: Optional[dict[str, Any]] = None,
    min_free_after: int = 0,
    stack_cap: int = 999,
) -> tuple[bool, str]:
    """Precheck whether crafting `qty` batches of `recipe` fits in backpack without HTTP 422 INVENTORY_FULL.

    - Stackable output that merges into an existing unequipped stack (existing + added <= stack_cap)
      consumes 0 new bag slots.
    - New stackable outputs require 1 free bag slot (+ `min_free_after` reserve).
    - Non-stackable outputs (equipment, non-stackable keys) require `qty * result_qty` free slots (+ reserve).
    """
    out_id = str(recipe.get("resultItemId") or "")
    out_def = (catalog_items or {}).get(out_id) or {}
    out_type = str(out_def.get("type") or "").lower()
    result_qty = max(1, int(recipe.get("resultQuantity") or 1))
    added = max(1, int(qty)) * result_qty
    free_slots = max(0, int(bag_cap) - int(bag_used))
    reserve = max(0, int(min_free_after))

    is_stackable = (
        out_type in ("resource", "consumable")
        and not bool(out_def.get("slot"))
        and out_type != "key"
    )
    if is_stackable and out_id:
        for item in inv or []:
            if not isinstance(item, dict) or item.get("equipped"):
                continue
            did = str(item.get("definitionId") or item.get("itemId") or "")
            if did != out_id:
                continue
            cur_q = int(item.get("quantity") if item.get("quantity") is not None else 1)
            if cur_q + added <= int(stack_cap):
                return True, "merges_existing_stack"
        if free_slots < 1:
            return False, "bag_full_no_slot"
        if free_slots < 1 + reserve:
            return False, "bag_reserve_protected"
        return True, "new_stack_slot_available"

    slots_needed = added
    if free_slots < slots_needed:
        return False, "bag_full_no_slot"
    if free_slots < slots_needed + reserve:
        return False, "bag_reserve_protected"
    return True, "slots_available"


def evaluate_self_supply(
    recipe: dict[str, Any],
    char: dict[str, Any],
    inv_counts: dict[str, int],
    catalog: Any,
    policy: Any,
    *,
    reserved_defs: Optional[set[str]] = None,
    bag_used: Optional[int] = None,
    bag_cap: Optional[int] = None,
) -> Optional[dict[str, Any]]:
    """Craft basic meals up to a small self-supply target (zero-profit allowed)."""
    if not bool(getattr(policy, "craft_allow_self_supply", True)):
        return None
    rid = str(recipe.get("id") or "")
    chowder_low = required_chowder_meals(policy)
    chowder_target = max(10, chowder_low + 4)
    targets = {"silverfin_chowder": (chowder_low, chowder_target), "silverfin_broth": (2, 5)}
    if rid not in targets:
        return None
    # V2.4: don't create a new silverfin_broth stack when bag is tight (<3 free slots)
    if (
        rid == "silverfin_broth"
        and int(inv_counts.get("silverfin_broth", 0)) <= 0
        and bag_used is not None
        and bag_cap is not None
        and (int(bag_cap) - int(bag_used)) < 3
    ):
        return None
    ingredients = recipe.get("ingredients") or []
    if not ingredients:
        return None
    if reserved_defs:
        for ing in ingredients:
            if str(ing.get("itemId") or "") in reserved_defs:
                return None
    if silverfin_protected_for_chowder(recipe, inv_counts, policy):
        return None
    low_threshold, target = targets[rid]
    out_id = str(recipe.get("resultItemId") or rid)
    have = int(inv_counts.get(out_id, 0))
    if have >= low_threshold:
        return None
    prof = str(recipe.get("professionId") or "")
    if catalog.profession_level(char, prof) < int(recipe.get("requiredLevel") or 1):
        return None
    result_qty = max(1, int(recipe.get("resultQuantity") or 1))
    need_batches = max(1, math.ceil((target - have) / result_qty))
    max_for_stack = max(0, (999 - have) // result_qty)
    max_craftable = min(need_batches, max_for_stack)
    for ing in ingredients:
        iid = str(ing.get("itemId") or "")
        q = max(1, int(ing.get("quantity") or 1))
        max_craftable = min(max_craftable, int(inv_counts.get(iid, 0)) // q)
    qty = min(int(getattr(policy, "craft_max_batch_consumable", 10)), max_craftable)
    if qty <= 0:
        return None
    return {
        "recipe_id": rid,
        "result_item_id": out_id,
        "profession_id": prof,
        "workshop_id": str((catalog.professions.get(prof) or {}).get("workshopId") or f"{prof}-workshop"),
        "quantity": int(qty),
        "result_quantity": result_qty,
        "expected_sell": 0,
        "material_cost": 0,
        "craft_fee": int(recipe.get("goldCost") or 0) * qty,
        "net_profit": 0,
        "margin": 0.0,
        "self_supply": True,
    }
