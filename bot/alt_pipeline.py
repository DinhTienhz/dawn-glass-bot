"""Phase 1E: Alt character quest pipeline selection logic (pure, testable)."""
from __future__ import annotations

from typing import Any, Optional


def pick_main_character(chars: list[dict[str, Any]], main_id: Optional[str]) -> Optional[dict[str, Any]]:
    if not chars:
        return None
    if main_id:
        for c in chars:
            if str(c.get("id")) == str(main_id):
                return c
    for name in ("HeroMain",):
        for c in chars:
            if str(c.get("name")) == name:
                return c
    return max(chars, key=lambda c: int(c.get("level") or 0))


def next_alt_name(
    chars: list[dict[str, Any]],
    default_names: tuple[str, ...] | list[str],
    exclude_names: set[str] | frozenset[str] | None = None,
) -> Optional[str]:
    used = {str(c.get("name")) for c in chars}
    if exclude_names:
        used |= {str(n) for n in exclude_names}
    for name in default_names:
        if name not in used:
            return name
    return None


def _alt_last_active_key(
    char: dict[str, Any],
    account_state: dict[str, Any],
    today: str,
) -> tuple[int, str, int, int, int, str]:
    """LRU sort key for fair alt rotation (smaller = less recently played -> picked first).

    Uses:
    1. Fewer sessions today (`daily_sessions_by_char[today]`),
    2. Older last active date across recorded `daily_sessions_by_char` history ("" if never played),
    3. Older `last_played_at_by_char[cid]` epoch timestamp (0 if unknown/never played),
    4. Not `last_selected_char_id` (avoids back-to-back repeats on ties),
    5. Lower level, then deterministic character id.
    """
    cid = str(char.get("id") or "")
    daily_all = account_state.get("daily_sessions_by_char") or {}
    today_map = daily_all.get(today) if isinstance(daily_all, dict) else {}
    today_cnt = max(0, int((today_map or {}).get(cid) or 0)) if isinstance(today_map, dict) else 0
    last_date = ""
    if isinstance(daily_all, dict):
        for day_k, day_v in daily_all.items():
            if isinstance(day_v, dict) and int(day_v.get(cid) or 0) > 0:
                dk = str(day_k)
                if dk > last_date:
                    last_date = dk
    lp_map = account_state.get("last_played_at_by_char") or {}
    last_ts = max(0, int(lp_map.get(cid) or 0)) if isinstance(lp_map, dict) else 0
    was_last = 1 if str(account_state.get("last_selected_char_id") or "") == cid else 0
    return (today_cnt, last_date, last_ts, was_last, int(char.get("level") or 0), cid)


def select_character(
    chars: list[dict[str, Any]],
    main_id: Optional[str],
    account_state: dict[str, Any],
    policy: Any,
    now_s: int,
    today: str,
) -> dict[str, Any]:
    """Decide which character (or whether to create an alt) to use for this session.

    Returns {"action": "main"|"alt"|"create_alt", "char": dict|None, "main_char": dict|None,
             "reason": str, "ratio": float}
    """
    main_char = pick_main_character(chars, main_id)
    if main_char is None:
        return {"action": "main", "char": None, "main_char": None, "reason": "no_chars", "ratio": 0.0}
    if not bool(getattr(policy, "enable_alt_quest_pipeline", True)):
        return {"action": "main", "char": main_char, "main_char": main_char, "reason": "pipeline_disabled", "ratio": 0.0}
    unlock_lv = int(getattr(policy, "alt_pipeline_unlock_main_level", 15))
    if int(main_char.get("level") or 0) < unlock_lv:
        return {"action": "main", "char": main_char, "main_char": main_char, "reason": "main_below_unlock_level", "ratio": 0.0}

    alt_ids = {str(x) for x in (account_state.get("alt_character_ids") or [])}
    main_cid = str(main_char.get("id"))
    daily = (account_state.get("daily_sessions_by_char") or {}).get(today) or {}
    total_sessions = sum(max(0, int(v or 0)) for v in daily.values())
    # Count any non-main character session as an alt session (even if created manually or untracked)
    alt_sessions = sum(
        max(0, int(v or 0))
        for cid, v in daily.items()
        if str(cid) != main_cid
    )
    ratio = (alt_sessions / total_sessions) if total_sessions > 0 else 0.0
    projected_ratio = (alt_sessions + 1) / (total_sessions + 1)
    max_ratio = float(getattr(policy, "alt_session_ratio", 0.30))
    # V4.0: Use projected ratio (alt+1)/(total+1) when total_sessions > 0 so selecting an alt
    # cannot push daily alt share above max_ratio (e.g. 3/11 -> 4/12=33.3% or 1/4 -> 2/5=40%).
    if max_ratio <= 0.0 or (total_sessions > 0 and projected_ratio > max_ratio + 1e-9):
        return {
            "action": "main",
            "char": main_char,
            "main_char": main_char,
            "reason": "alt_session_ratio_reached",
            "ratio": ratio,
            "projected_ratio": projected_ratio,
        }

    all_alts = [c for c in chars if str(c.get("id")) != main_cid]
    cap_level = int(getattr(policy, "alt_target_level_cap", 12))
    incomplete_alts = [c for c in all_alts if int(c.get("level") or 0) < cap_level]
    if incomplete_alts:
        # Prefer tracked alts first, rotating by least-recently-played
        tracked = [c for c in incomplete_alts if str(c.get("id")) in alt_ids]
        pool = tracked or incomplete_alts
        chosen = min(pool, key=lambda c: _alt_last_active_key(c, account_state, today))
        return {
            "action": "alt",
            "char": chosen,
            "main_char": main_char,
            "reason": "continue_alt",
            "ratio": ratio,
            "projected_ratio": projected_ratio,
        }

    rotate_capped = bool(getattr(policy, "alt_rotate_capped_alts", True))

    def _pick_capped_alt_lru() -> dict[str, Any]:
        tracked_all = [c for c in all_alts if str(c.get("id")) in alt_ids]
        pool = tracked_all or all_alts
        return min(pool, key=lambda c: _alt_last_active_key(c, account_state, today))

    # V3.3: If existing alts are at/above cap_level and any of them has not played today yet,
    # rotate the least-recently-played existing alt instead of starving them or churning new alts.
    if rotate_capped and all_alts:
        unplayed_today = [
            c for c in all_alts
            if max(0, int((daily or {}).get(str(c.get("id") or "")) or 0)) == 0
        ]
        if unplayed_today:
            tracked_unplayed = [c for c in unplayed_today if str(c.get("id")) in alt_ids]
            pool = tracked_unplayed or unplayed_today
            chosen = min(pool, key=lambda c: _alt_last_active_key(c, account_state, today))
            return {
                "action": "alt",
                "char": chosen,
                "main_char": main_char,
                "reason": "rotate_alt_lru",
                "ratio": ratio,
                "projected_ratio": projected_ratio,
            }

    max_alts = int(getattr(policy, "alt_max_count", 4))
    account_cap = int(getattr(policy, "max_characters_per_account", 5))
    if len(chars) >= min(1 + max_alts, account_cap):
        if rotate_capped and all_alts:
            chosen = _pick_capped_alt_lru()
            return {
                "action": "alt",
                "char": chosen,
                "main_char": main_char,
                "reason": "rotate_alt_lru",
                "ratio": ratio,
                "projected_ratio": projected_ratio,
            }
        return {
            "action": "main",
            "char": main_char,
            "main_char": main_char,
            "reason": "max_characters_reached",
            "ratio": ratio,
            "projected_ratio": projected_ratio,
        }
    last_created = int(account_state.get("last_alt_created_at") or 0)
    gap_s = int(float(getattr(policy, "alt_min_creation_gap_hours", 24.0)) * 3600)
    if last_created and (now_s - last_created) < gap_s:
        if rotate_capped and all_alts:
            chosen = _pick_capped_alt_lru()
            return {
                "action": "alt",
                "char": chosen,
                "main_char": main_char,
                "reason": "rotate_alt_lru",
                "ratio": ratio,
                "projected_ratio": projected_ratio,
            }
        return {
            "action": "main",
            "char": main_char,
            "main_char": main_char,
            "reason": "alt_creation_rate_limited",
            "ratio": ratio,
            "projected_ratio": projected_ratio,
        }
    name = next_alt_name(chars, getattr(policy, "default_character_names", ()))
    if not name:
        if rotate_capped and all_alts:
            chosen = _pick_capped_alt_lru()
            return {
                "action": "alt",
                "char": chosen,
                "main_char": main_char,
                "reason": "rotate_alt_lru",
                "ratio": ratio,
                "projected_ratio": projected_ratio,
            }
        return {
            "action": "main",
            "char": main_char,
            "main_char": main_char,
            "reason": "no_alt_name_available",
            "ratio": ratio,
            "projected_ratio": projected_ratio,
        }
    return {
        "action": "create_alt",
        "char": None,
        "main_char": main_char,
        "name": name,
        "reason": "create_alt_due",
        "ratio": ratio,
        "projected_ratio": projected_ratio,
    }


def precious_item_ids_for_bank(
    char: dict[str, Any],
    catalog_items: dict[str, Any],
    *,
    include_keys: bool = False,
) -> list[tuple[str, int]]:
    """Items alts should transfer to the shared Account Bank (only when slots are safe).

    Excludes equipped, character-bound (e.g. initiate dungeon keys), and favorite items.
    Includes cards, rare equipment with >=2 card slots, Memory Dust, and (only when
    `include_keys=True`) non-bound dungeon keys. V2.1c callers pass `include_keys=False`
    so dungeon keys are never pushed into Bank where `recover_key` returns 422 QUEST_KEY_OWNED.
    """
    out: list[tuple[str, int]] = []
    for item in char.get("inventory") or []:
        if item.get("equipped") or item.get("favorite") or item.get("bound"):
            continue
        item_id = str(item.get("id") or "").strip()
        def_id = str(item.get("definitionId") or item.get("itemId") or "").strip()
        if not item_id or not def_id:
            continue
        idef = catalog_items.get(def_id) or {}
        if idef.get("bound"):
            continue
        itype = str(idef.get("type") or "").lower()
        rarity = str(item.get("rarity") or idef.get("rarity") or "").lower()
        qty = int(item.get("quantity") if item.get("quantity") is not None else 1)
        if qty <= 0:
            continue
        is_key = itype == "key" or def_id.endswith("_key")
        if is_key:
            if include_keys:
                out.append((item_id, qty))
            continue
        if itype == "card":
            out.append((item_id, qty))
        elif itype == "equipment" and rarity == "rare" and int(item.get("cardSlots") or 0) >= 2:
            out.append((item_id, 1))
        elif def_id == "memory_dust":
            out.append((item_id, qty))
    return out
