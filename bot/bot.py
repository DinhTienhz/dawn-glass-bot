"""Main DawnGlass Phase-1 autonomous Gold-optimization bot runner & CLI."""
from __future__ import annotations

import argparse
import datetime
import json
import math
import random
import re
import signal
import sys
import threading
import time
import urllib.error
from typing import Any, Callable, Optional
from zoneinfo import ZoneInfo

from .client import ApiHttpError, DawnGlassClient, TurnstileRegistrationBlocker
from .colyseus import ColyseusCommandError
from .config import BotConfig
from .humanize import HumanScheduler, ProcessLock
from . import market as market_rules
from . import crafting as craft_rules
from . import alt_pipeline as alt_rules
from . import dungeon as dungeon_rules
from .logger import EventLogger, StateStore
from .strategy import (
    ActionPlan,
    GameCatalog,
    STAT_WEIGHTS,
    StrategyEngine,
    bag_used_and_cap,
    effective_item_stats,
    encounter_group_signature,
    extract_roaming_monster_id,
    is_protected_dismantle_rarity,
    monster_family,
    resolve_own_player_unit,
)
from .wallet_auth import WalletTurnstileRegistrationBlocker
from .wallet_register_browser import WalletRegisterBrowserFlow


class DawnGlassBot:
    """Orchestrates human-paced sessions, survival, quests, farming, and economy optimization."""

    def __init__(self, config: BotConfig):
        self.config = config
        self.logger = EventLogger(config.logs_dir / "bot_events.jsonl")
        self.state = StateStore(config.state_dir / "bot_state.json")
        self.account_state = StateStore(
            config.state_dir / "account_state.json",
            defaults={
                "main_character_id": None,
                "alt_character_ids": [],
                "last_alt_created_at": 0,
                "daily_sessions_by_char": {},
                "last_played_at_by_char": {},
                "last_selected_char_id": None,
                "bank_gold_snapshot": None,
                "bank_key_defs": [],
                "achievements_claimed_account_wide": False,
            },
        )
        self.chars_state_dir = config.state_dir / "characters"
        self._active_char_id: Optional[str] = None
        self._session_selected: bool = False
        self._session_char_id: Optional[str] = None
        self._session_char_entry: Optional[dict[str, Any]] = None
        self.market_state = StateStore(
            config.state_dir / "market_state.json",
            defaults={
                "price_cache": {},
                "listing_meta": {},
                "item_reprice_counts": {},
                "sales_total_gold": 0,
                "sales_history": [],
                "sales_history_total": 0,
                "acked_market_event_ids": [],
                "fees_total_gold": 0,
                "expected_sales_gold": 0,
                "last_market_sync_at": 0,
                "last_other_chars_market_sync_at": 0,
                "craft_skip_until": {},
                "craft_session_gold_spent": 0,
                "crafts_total_gold_fee_spent": 0,
                "crafts_completed_count": 0,
                "crafts_estimated_profit_gold": 0,
                "updated_at": None,
            },
        )
        self._last_canceled_listing_id: Optional[str] = None
        self.scheduler = HumanScheduler(
            config.schedule,
            state_path=config.state_dir / "scheduler_state.json",
        )
        self.catalog = GameCatalog.load(config.game_data_path)
        self.strategy = StrategyEngine(self.catalog, config.combat, config.economy)
        self.client = DawnGlassClient(config, self.logger, self.scheduler)
        self._last_quest_step_sig: tuple[Any, ...] = ()
        self._same_quest_step_count: int = 0
        self._too_far_skip_until: dict[str, float] = {}
        self._node_cooldown_until: dict[str, float] = {}
        self._blocked_gather_maps_until: dict[str, float] = {}
        self._stale_battle_skip_until: dict[str, tuple[str, float]] = {}
        self._craft_session_gold_spent: int = 0
        self._battle_priority_monsters: list[str] = []
        self._alt_bank_items_skip_until: float = 0.0
        self._last_idle_log_sig: Optional[tuple[Any, ...]] = None
        self._last_idle_log_at: float = 0.0
        self._last_quest_block_log_at: dict[str, float] = {}
        self._last_recoveries_skip_warn: dict[str, tuple[float, tuple[Any, ...]]] = {}
        self._recoveries_reserve_logged_at: dict[str, tuple[float, tuple[Any, ...]]] = {}
        self._bag_overflow_bank_skip_until: dict[str, tuple[float, int]] = {}
        self._market_skip_logged_at: dict[tuple[str, str, str], float] = {}
        self._craft_bag_full_logged_at: dict[tuple[str, str], float] = {}
        self._market_too_far_logged_at: dict[str, float] = {}
        self._bank_items_cache: Optional[list[dict[str, Any]]] = None
        self._bank_items_cache_at: float = 0.0
        self._bank_capacity_cache: Optional[int] = None
        self._bank_probe_far_until: float = 0.0
        self._dungeon_bank_withdraw_pending: dict[str, bool] = {}
        self._dungeon_key_owned_pending_bank_check: dict[str, bool] = {}
        self._dungeon_key_owned_warn_at: dict[tuple[str, str], float] = {}
        self._dungeon_key_owned_recheck_until: dict[str, int] = {}
        self._transient_error_history: dict[tuple[str, str], list[float]] = {}
        self._dismantle_protected_logged_at: dict[tuple[str, ...], float] = {}
        self._battle_reconcile_attempts: dict[tuple[str, str], int] = {}
        self._item_name_to_def_id: Optional[dict[str, str]] = None
        self._battle_reconcile_warned: set[tuple[str, str]] = set()
        self._active_battle_backoff_streak: int = 0
        self._chars_needing_market_hub: set[str] = set()
        self._session_error_cleared_char_id: Optional[str] = None

    TRANSIENT_WARN_WINDOW_S: float = 600.0
    TRANSIENT_WARN_REPEAT_THRESHOLD: int = 3
    DISMANTLE_PROTECTED_LOG_THROTTLE_S: float = 1800.0

    PER_CHAR_STATE_KEYS = (
        "consecutive_losses",
        "consecutive_errors",
        "last_error",
        "last_error_at",
        "last_error_cleared_at",
        "last_error_screenshot",
        "battles_won",
        "battles_lost",
        "quests_completed",
        "crafts_completed",
        "gather_nodes_harvested",
        "achievements_claimed",
        "achievement_409_ids",
        "last_opportunistic_gather_at",
        "profession_levels",
        "items_dismantled",
        "total_dust_dismantled",
        "smithy_mode",
        "last_town_trip_at",
        "smithy_cooldown_until",
        "dungeon_cooldown_until",
        "dungeon_fail_level_bump",
        "dungeon_rooms_cleared",
        "dungeon_runs_completed",
        "dungeon_runs_failed",
        "dungeon_last_gate_reason",
        "dungeon_key_recover_cooldown_until",
        "lost_encounters_until",
        "aborted_encounters_until",
        "aborted_battles_until",
        "last_battle_encounter_id",
        "last_battle_map_id",
        "last_loss_at",
        "last_loss_encounter_id",
        "loss_guard_handled_at",
        "quest_blocked_until",
        "quest_blocked_reason",
        "blocked_hunt_targets_until",
        "last_map_id",
        "last_level",
        "last_xp",
        "last_gold",
        "last_energy",
        "last_hp",
        "last_max_hp",
        "tracked_quest_id",
    )

    @staticmethod
    def _safe_char_filename(char_id: str) -> str:
        raw = str(char_id or "").strip()
        cleaned = re.sub(r"[^A-Za-z0-9._-]", "_", raw).strip(".")
        if not cleaned or cleaned in (".", ".."):
            raise ValueError(f"Unsafe character id for state filename: {char_id!r}")
        return cleaned

    def _char_state_path(self, char_id: str) -> Any:
        return self.chars_state_dir / f"{self._safe_char_filename(char_id)}.json"

    def _char_state_defaults(self) -> dict[str, Any]:
        defaults = {k: StateStore._defaults().get(k) for k in self.PER_CHAR_STATE_KEYS}
        defaults.update({
            "consecutive_losses": 0,
            "consecutive_errors": 0,
            "smithy_mode": "outdoor",
            "achievement_409_ids": [],
            "dungeon_cooldown_until": {},
            "dungeon_fail_level_bump": {},
            "dungeon_rooms_cleared": 0,
            "dungeon_runs_completed": 0,
            "dungeon_runs_failed": 0,
            "dungeon_last_gate_reason": "",
            "dungeon_key_recover_cooldown_until": 0,
            "lost_encounters_until": {},
            "aborted_encounters_until": {},
            "aborted_battles_until": {},
            "last_battle_encounter_id": None,
            "last_battle_map_id": None,
            "last_loss_at": 0,
            "last_loss_encounter_id": None,
            "loss_guard_handled_at": 0,
            "quest_blocked_until": {},
            "quest_blocked_reason": {},
            "blocked_hunt_targets_until": {},
            "last_xp": 0,
            "tracked_quest_id": None,
        })
        return defaults

    def _char_state_store(self, char_id: str) -> StateStore:
        return StateStore(self._char_state_path(char_id), defaults=self._char_state_defaults())

    def _save_active_char_state(self) -> None:
        cid = self._active_char_id
        if not cid:
            return
        payload = {k: self.state.data.get(k) for k in self.PER_CHAR_STATE_KEYS if k in self.state.data}
        if payload:
            self._char_state_store(cid).update(**payload)

    def _activate_character(self, char_id: str, char_entry: Optional[dict[str, Any]] = None) -> None:
        if not char_id:
            return
        if str(char_id) == str(self._active_char_id):
            if self.state.normalize_stale_error(persist=True):
                self._save_active_char_state()
            return
        switching = self._active_char_id is not None
        if switching:
            self._save_active_char_state()
        cid = str(char_id)
        char_path = self._char_state_path(cid)
        defaults = self._char_state_defaults()
        # One-time migration: preserve legacy bot_state.json counters if this char was already the active char
        if not char_path.exists() and str(self.state.data.get("active_character_id") or "") == cid:
            migrated = {k: self.state.data.get(k, defaults.get(k)) for k in self.PER_CHAR_STATE_KEYS}
            store = self._char_state_store(cid)
            store.update(**migrated)
        else:
            store = self._char_state_store(cid)
        for k in self.PER_CHAR_STATE_KEYS:
            self.state.data[k] = store.data.get(k, defaults.get(k))
        self.state.normalize_stale_error(persist=False)
        if switching:
            self._last_quest_step_sig = ()
            self._same_quest_step_count = 0
            self._too_far_skip_until.clear()
            self._node_cooldown_until.clear()
            self._blocked_gather_maps_until.clear()
            self._craft_session_gold_spent = 0
            self._alt_bank_items_skip_until = 0.0
            self._last_idle_log_sig = None
            self._last_idle_log_at = 0.0
            self._last_quest_block_log_at.clear()
            self._bank_probe_far_until = 0.0
            self._dungeon_bank_withdraw_pending.clear()
            self._dungeon_key_owned_pending_bank_check.clear()
            self._dungeon_key_owned_recheck_until.clear()
        self._active_char_id = cid
        self.state.update(
            active_character_id=cid,
            active_character_name=(char_entry or {}).get("name") if isinstance(char_entry, dict) else self.state.data.get("active_character_name"),
        )
        if not char_path.exists():
            self._save_active_char_state()

    def _is_alt_character(self, char_id: str) -> bool:
        acc = self.account_state.data
        cid = str(char_id)
        main_id = acc.get("main_character_id")
        alts = {str(x) for x in (acc.get("alt_character_ids") or [])}
        return cid in alts and (not main_id or cid != str(main_id))

    def _record_daily_session(
        self, cid: str, today: Optional[str] = None, now_ts: Optional[int] = None
    ) -> None:
        tz = ZoneInfo(self.config.schedule.timezone)
        day_key = today or datetime.datetime.now(tz).strftime("%Y-%m-%d")
        daily = dict(self.account_state.data.get("daily_sessions_by_char") or {})
        daymap = dict(daily.get(day_key) or {})
        daymap[str(cid)] = int(daymap.get(str(cid)) or 0) + 1
        daily[day_key] = daymap
        # Prune old dates beyond last 14 days to keep account_state.json bounded
        if len(daily) > 14:
            for old_day in sorted(daily.keys())[:-14]:
                daily.pop(old_day, None)
        last_played = dict(self.account_state.data.get("last_played_at_by_char") or {})
        last_played[str(cid)] = int(now_ts if now_ts is not None else time.time())
        self.account_state.update(
            daily_sessions_by_char=daily,
            last_played_at_by_char=last_played,
            last_selected_char_id=str(cid),
        )

    def _backfill_last_played_from_char_states(self, chars: list[dict[str, Any]]) -> None:
        """Seed missing last_played_at_by_char entries from per-char state updated_at for accurate LRU ordering."""
        last_played = dict(self.account_state.data.get("last_played_at_by_char") or {})
        changed = False
        for c in chars or []:
            if not isinstance(c, dict):
                continue
            cid = str(c.get("id") or "").strip()
            if not cid or int(last_played.get(cid) or 0) > 0:
                continue
            cpath = self._char_state_path(cid)
            if not cpath.exists():
                continue
            try:
                raw = json.loads(cpath.read_text())
                if isinstance(raw, dict) and raw.get("updated_at"):
                    ts_val, _ = self._parse_market_event_ts(raw.get("updated_at"), 0)
                    if ts_val > 0:
                        last_played[cid] = ts_val
                        changed = True
            except Exception:
                continue
        if changed:
            self.account_state.update(last_played_at_by_char=last_played)

    def select_character_for_session(self, *, force: bool = False) -> Optional[dict[str, Any]]:
        """Pick main/alt (or create one alt, respecting gates) once per session process."""
        if self._session_selected and not force:
            return self._session_char_entry
        chars = self.client.list_characters()
        if not chars:
            self._session_selected = False
            return None
        acc = self.account_state.data
        main_char = alt_rules.pick_main_character(chars, acc.get("main_character_id"))
        if main_char and str(acc.get("main_character_id") or "") != str(main_char["id"]):
            alt_ids = [str(x) for x in (acc.get("alt_character_ids") or []) if str(x) != str(main_char["id"])]
            self.account_state.update(main_character_id=str(main_char["id"]), alt_character_ids=alt_ids)
        self._backfill_last_played_from_char_states(chars)
        tz = ZoneInfo(self.config.schedule.timezone)
        today = datetime.datetime.now(tz).strftime("%Y-%m-%d")
        now = int(time.time())
        decision = alt_rules.select_character(
            chars, self.account_state.data.get("main_character_id") or (main_char or {}).get("id"),
            self.account_state.data, self.config.economy, now, today,
        )
        action = str(decision.get("action") or "main")
        chosen = decision.get("char")
        if action == "create_alt":
            tried_names: set[str] = set()
            cand_name = decision.get("name")
            created: Optional[dict[str, Any]] = None
            while cand_name:
                tried_names.add(str(cand_name))
                try:
                    created = self.client.create_character(
                        name=str(cand_name), class_id=self.config.economy.primary_class
                    )
                    self.logger.emit(
                        "alt_character_created", character_id=created.get("id"), name=cand_name,
                        char_level=created.get("level"), reason=decision.get("reason"),
                    )
                    alt_ids = list(self.account_state.data.get("alt_character_ids") or [])
                    if created.get("id") and str(created["id"]) not in [str(x) for x in alt_ids]:
                        alt_ids.append(str(created["id"]))
                    self.account_state.update(alt_character_ids=alt_ids, last_alt_created_at=now)
                    chosen = created
                    chars = chars + [created]
                    break
                except ApiHttpError as exc:
                    self.logger.emit(
                        "alt_character_create_failed", level="WARN", name=cand_name,
                        status=exc.status, error=str(exc)[:200],
                    )
                    # Only retry another candidate name on explicit 409 name conflict
                    if exc.status == 409:
                        cand_name = alt_rules.next_alt_name(
                            chars, self.config.economy.default_character_names, exclude_names=tried_names
                        )
                        continue
                    break
                except Exception as exc:
                    self.logger.emit(
                        "alt_character_create_failed", level="WARN", name=cand_name, error=str(exc)[:200],
                    )
                    break
            if created is None:
                chosen = decision.get("main_char") or main_char
                action = "main"
        chosen = chosen or main_char or chars[0]
        main_id = self.account_state.data.get("main_character_id") or (main_char or {}).get("id")
        if str(chosen.get("id")) != str(main_id):
            alt_ids = list(self.account_state.data.get("alt_character_ids") or [])
            if str(chosen.get("id")) not in [str(x) for x in alt_ids]:
                alt_ids.append(str(chosen.get("id")))
                self.account_state.update(alt_character_ids=alt_ids)
        cid = str(chosen.get("id"))
        self._record_daily_session(cid, today=today)
        self._session_selected = True
        self._session_char_id = cid
        self._session_char_entry = chosen
        self.logger.emit(
            "character_selected_for_session",
            character_id=cid,
            name=chosen.get("name"),
            action=action,
            reason=decision.get("reason"),
            alt_session_ratio=round(float(decision.get("ratio") or 0.0), 3),
            projected_alt_session_ratio=round(float(decision.get("projected_ratio") or 0.0), 3),
        )
        return chosen

    def _alt_bank_item_sweep(
        self, char: dict[str, Any], char_id: str, *, already_at_bank: bool = False
    ) -> int:
        """Move precious items to shared Account Bank when >= reserve slots remain free.

        Live server requires standing at `dawnglass-bank` (LW-H0 (6, 18)) for GET /v1/bank
        and POST /v1/inventory/moves (`422 BANK_TOO_FAR` otherwise).
        """
        eco = self.config.economy
        # V2.1c: never deposit dungeon keys into Bank (prevents 422 QUEST_KEY_OWNED lockout on Main)
        candidates = alt_rules.precious_item_ids_for_bank(char, self.catalog.items, include_keys=False)
        if not candidates:
            return 0
        hub = str(eco.town_hub_map)
        if not already_at_bank:
            svc = self.catalog.find_service("dawnglass-bank", preferred_maps=[hub])
            if svc and svc[0] and isinstance(svc[1].get("approach"), dict) and "x" in svc[1]["approach"] and "y" in svc[1]["approach"]:
                bank_map = str(svc[0])
                try:
                    if str(char.get("currentMapId") or "") != bank_map:
                        char = self._travel_to_hub_and_refresh(char, bank_map)
                        self._persist_char_state(char)
                    if str(char.get("currentMapId") or "") != bank_map:
                        raise RuntimeError(f"Not on bank map {bank_map} (current={char.get('currentMapId')})")
                    mdef_bank = self.catalog.maps.get(bank_map) or {}
                    self.client.move_to_position(
                        char_id,
                        svc[1]["approach"],
                        current_pos=char.get("position"),
                        map_width=int(mdef_bank.get("width", 24)),
                        map_height=int(mdef_bank.get("height", 24)),
                        blocked_positions=self._map_blocked_positions(bank_map),
                        blocked_edges=self.catalog.map_blocked_edges(bank_map),
                    )
                    self.scheduler.sleep_human()
                except Exception as exc:
                    self.logger.emit(
                        "alt_bank_items_skipped", level="WARN", char_id=char_id,
                        reason="bank_move_failed", error=str(exc)[:200],
                    )
                    return 0
        try:
            bank = self.client.get_bank(char_id)
        except Exception as exc:
            self.logger.emit("alt_bank_items_skipped", level="WARN", char_id=char_id, error=str(exc)[:200])
            return 0
        if not isinstance(bank, dict):
            return 0
        bank_items_list = self._update_bank_snapshot(bank)
        cap = int(bank.get("capacity") or 20)
        used = sum(1 for it in bank_items_list if not (isinstance(it, dict) and it.get("equipped")))
        free = max(0, cap - used)
        reserve = int(eco.alt_bank_item_reserve_slots)

        # Index existing bank stack quantities by definitionId (for stackable merge & 999 cap)
        bank_qty_by_def: dict[str, int] = {}
        for bi in bank_items_list:
            if not isinstance(bi, dict):
                continue
            bdef = str(bi.get("definitionId") or bi.get("itemId") or "")
            if bdef:
                bank_qty_by_def[bdef] = bank_qty_by_def.get(bdef, 0) + int(bi.get("quantity") if bi.get("quantity") is not None else 1)

        inv_by_id = {str(it.get("id") or ""): it for it in (char.get("inventory") or []) if isinstance(it, dict)}
        moved = 0
        skipped_for_reserve = False
        for item_id, qty in candidates:
            inv_it = inv_by_id.get(str(item_id)) or {}
            def_id = dungeon_rules.item_def_id(inv_it)
            idef = self.catalog.items.get(def_id) or {}
            # Defense-in-depth: never deposit dungeon keys into Bank
            if self._is_dungeon_key_def(def_id, idef):
                continue
            is_equip = str(idef.get("type") or "").lower() == "equipment" or bool(inv_it.get("slot") or idef.get("slot"))
            deposit_qty = max(1, int(qty))
            existing_bank_qty = bank_qty_by_def.get(def_id, 0) if def_id else 0
            merges_existing = (not is_equip) and bool(def_id) and (existing_bank_qty > 0)
            if not is_equip and def_id:
                max_add = max(0, int(eco.memory_dust_cap) - existing_bank_qty)
                if max_add <= 0:
                    continue
                deposit_qty = min(deposit_qty, max_add)
            if not merges_existing and free <= reserve:
                skipped_for_reserve = True
                continue
            self.scheduler.sleep_human()
            try:
                res = self.client.bank_move_item(char_id, item_id, "deposit", deposit_qty)
                moved += 1
                if def_id:
                    bank_qty_by_def[def_id] = existing_bank_qty + deposit_qty
                if isinstance(res, dict) and isinstance(res.get("bank"), dict):
                    rb = res["bank"]
                    self._update_bank_snapshot(rb)
                    rcap = int(rb.get("capacity") or cap)
                    ritems = rb.get("items")
                    if isinstance(ritems, list):
                        free = max(0, rcap - sum(1 for it in ritems if not (isinstance(it, dict) and it.get("equipped"))))
                    elif not merges_existing:
                        free = max(0, free - 1)
                elif not merges_existing:
                    free = max(0, free - 1)
                self.logger.emit(
                    "alt_bank_item_deposited", char_id=char_id, item_id=item_id,
                    quantity=deposit_qty, free_slots_left=free,
                )
            except Exception as exc:
                self.logger.emit(
                    "alt_bank_item_deposit_failed", level="WARN",
                    char_id=char_id, item_id=item_id, error=str(exc)[:200],
                )
        if moved:
            self._alt_bank_items_skip_until = 0.0
            self.logger.emit("alt_bank_items_swept", char_id=char_id, count=moved)
        elif skipped_for_reserve or free <= reserve:
            self._alt_bank_items_skip_until = time.time() + max(60, int(eco.town_hub_min_interval_s))
            self.logger.emit(
                "alt_bank_items_skipped", char_id=char_id, reason="bank_slots_reserved",
                free_slots=free, reserve=reserve,
            )
        return moved

    def _active_listing_item_ids(
        self, char_id: str, raw_listings: Optional[list[dict[str, Any]]] = None
    ) -> set[str]:
        """Collect item instance IDs tied to active listings (live API + local listing_meta)."""
        out: set[str] = set()
        cid = str(char_id or "")
        for lst in (raw_listings or []):
            if not isinstance(lst, dict):
                continue
            if str(lst.get("status", "ACTIVE")).upper() != "ACTIVE":
                continue
            for cand_id in (
                lst.get("itemId"),
                (lst.get("item") or {}).get("id") if isinstance(lst.get("item"), dict) else None,
            ):
                s = str(cand_id or "").strip()
                if s:
                    out.add(s)
        for meta in (self.market_state.data.get("listing_meta") or {}).values():
            if not isinstance(meta, dict):
                continue
            m_cid = str(meta.get("char_id") or "")
            if m_cid and cid and m_cid != cid:
                continue
            s = str(meta.get("item_id") or "").strip()
            if s:
                out.add(s)
        return out

    def _self_supply_craft_reserved_defs(
        self, char: dict[str, Any], *, quest_reserved: Optional[set[str]] = None
    ) -> set[str]:
        """Ingredients needed by imminent self-supply meal crafts (avoid banking them pre-craft)."""
        eco = self.config.economy
        if not bool(getattr(eco, "enable_craft_arbitrage", True)) or not bool(getattr(eco, "craft_allow_self_supply", True)):
            return set()
        inv_counts: dict[str, int] = {}
        for item in char.get("inventory") or []:
            if not isinstance(item, dict) or item.get("equipped"):
                continue
            did = str(item.get("definitionId") or item.get("itemId") or "")
            if not did:
                continue
            q = item.get("quantity")
            inv_counts[did] = inv_counts.get(did, 0) + int(q if q is not None else 1)
        reserved: set[str] = set()
        # Keep dungeon HP meal prep ingredients out of bag-overflow banking while below meal requirement
        if (
            int(char.get("level") or 1) >= 14
            and bool(getattr(eco, "enable_dungeon_farm", True))
            and int(inv_counts.get("silverfin_chowder", 0)) < int(getattr(eco, "dungeon_min_hp_meals", 14) or 14)
        ):
            reserved.update(("silverfin", "dewcap_milk"))
        for rid in ("silverfin_chowder", "silverfin_broth"):
            recipe = self.catalog.recipes.get(rid)
            if not recipe:
                continue
            sup = craft_rules.evaluate_self_supply(
                recipe, char, inv_counts, self.catalog, eco, reserved_defs=quest_reserved
            )
            if sup:
                for ing in recipe.get("ingredients") or []:
                    if isinstance(ing, dict):
                        iid = str(ing.get("itemId") or ing.get("definitionId") or "").strip()
                        if iid:
                            reserved.add(iid)
        return reserved

    def _bag_overflow_candidates(
        self,
        char: dict[str, Any],
        char_id: str,
        *,
        active_listing_item_ids: Optional[set[str]] = None,
        craft_reserved_defs: Optional[set[str]] = None,
        bank_qty_by_def: Optional[dict[str, int]] = None,
    ) -> list[Any]:
        quest_reserved = market_rules.active_quest_reserved_defs(
            char.get("questProgress"), self.catalog.quests, self.catalog.recipes
        )
        listing_ids = (
            active_listing_item_ids
            if active_listing_item_ids is not None
            else self._active_listing_item_ids(char_id)
        )
        return market_rules.select_bank_overflow_candidates(
            char,
            self.catalog.items,
            self.config.economy,
            reserved_defs=quest_reserved,
            active_listing_item_ids=listing_ids,
            craft_reserved_defs=craft_reserved_defs,
            bank_qty_by_def=bank_qty_by_def,
        )

    def _bag_overflow_on_cooldown(self, char_id: str, bag_used: int) -> bool:
        entry = self._bag_overflow_bank_skip_until.get(str(char_id))
        if not entry:
            return False
        until_ts, prev_used = entry
        return time.time() < float(until_ts) and int(prev_used) == int(bag_used)

    @staticmethod
    def _is_bag_full_api_error(exc: ApiHttpError) -> bool:
        if int(getattr(exc, "status", 0) or 0) not in (400, 409, 422):
            return False
        code_up = str(getattr(exc, "code", "") or "").upper()
        body_up = str(getattr(exc, "body", "") or "").upper()
        markers = (
            "BAG_FULL",
            "INVENTORY_FULL",
            "BACKPACK_FULL",
            "BACKPACK IS FULL",
            "BAG IS FULL",
            "NO_BAG_SPACE",
            "INSUFFICIENT_SPACE",
        )
        return any(m in code_up or m in body_up for m in markers)

    @staticmethod
    def _is_market_too_far_error(exc: ApiHttpError) -> bool:
        if int(getattr(exc, "status", 0) or 0) != 422:
            return False
        code_up = str(getattr(exc, "code", "") or "").upper()
        body_up = str(getattr(exc, "body", "") or "").upper()
        return code_up == "MARKET_TOO_FAR" or "MARKET_TOO_FAR" in body_up or "VISIT DAWNGLASS MARKET" in body_up

    @staticmethod
    def _is_near_pos(
        char: dict[str, Any], map_id: str, approach: Any, *, max_dist: int = 1
    ) -> bool:
        if str(char.get("currentMapId") or "") != str(map_id):
            return False
        if not isinstance(approach, dict) or "x" not in approach or "y" not in approach:
            return True
        pos = char.get("position")
        if not isinstance(pos, dict) or "x" not in pos or "y" not in pos:
            return False
        dist = abs(int(pos["x"]) - int(approach["x"])) + abs(int(pos["y"]) - int(approach["y"]))
        return dist <= int(max_dist)

    def _cached_bank_qty_by_def(self) -> dict[str, int]:
        out: dict[str, int] = {}
        for bi in (self._bank_items_cache or []):
            if not isinstance(bi, dict) or bi.get("equipped"):
                continue
            bdef = dungeon_rules.item_def_id(bi)
            if not bdef:
                continue
            q = bi.get("quantity")
            out[bdef] = out.get(bdef, 0) + (1 if q is None else int(q))
        return out

    def _emit_market_too_far_throttled(self, char_id: str, context: str, *, error: str = "") -> None:
        cid = str(char_id)
        now_m = time.monotonic()
        cooldown = float(getattr(self.config.economy, "market_skip_log_cooldown_s", 1800) or 1800)
        last = float(self._market_too_far_logged_at.get(cid, 0.0) or 0.0)
        if cooldown > 0 and last > 0 and (now_m - last) < cooldown:
            return
        self._market_too_far_logged_at[cid] = now_m
        self.logger.emit(
            "market_sync_skipped_too_far",
            level="INFO",
            char_id=cid,
            context=context,
            error=str(error)[:160],
        )

    def _emit_craft_bag_full_throttled(
        self, char_id: str, recipe_id: str, reason: str, bag_used: int, bag_cap: int
    ) -> None:
        key = (str(char_id), str(recipe_id))
        now_m = time.monotonic()
        cooldown = float(getattr(self.config.economy, "market_skip_log_cooldown_s", 1800) or 1800)
        last = float(self._craft_bag_full_logged_at.get(key, 0.0) or 0.0)
        if cooldown > 0 and last > 0 and (now_m - last) < cooldown:
            return
        self._craft_bag_full_logged_at[key] = now_m
        self.logger.emit(
            "craft_arbitrage_skipped_bag_full",
            level="INFO",
            char_id=str(char_id),
            recipe_id=str(recipe_id),
            reason=str(reason),
            bag_used=int(bag_used),
            bag_cap=int(bag_cap),
        )

    def _emit_recoveries_deferred_info(
        self,
        *,
        char_id: str,
        recoveries: int,
        bag_used: int,
        bag_cap: int,
        reason: str = "bag_reserve_protected",
    ) -> bool:
        """Emit throttled INFO when recoveries are intentionally deferred to preserve bag reserve."""
        cid = str(char_id)
        interval = max(60, int(getattr(self.config.economy, "market_recoveries_warn_interval_s", 1800)))
        sig = (int(bag_used), int(bag_cap), str(reason))
        now_mono = time.monotonic()
        prev = self._recoveries_reserve_logged_at.get(cid)
        if prev is not None:
            prev_at, prev_sig = prev
            if prev_sig == sig and (now_mono - prev_at) < interval:
                return True
        self._recoveries_reserve_logged_at[cid] = (now_mono, sig)
        self.logger.emit(
            "market_recoveries_deferred_reserve",
            level="INFO",
            char_id=cid,
            recoveries=int(recoveries),
            bag_used=int(bag_used),
            bag_cap=int(bag_cap),
            reason=str(reason),
        )
        return False

    def _consume_energy_meal_for_bag_space(
        self, char: dict[str, Any], char_id: str
    ) -> tuple[dict[str, Any], bool]:
        """Safely consume a small out-of-combat Energy consumable stack (e.g. silverfin_broth) to free 1 bag slot.

        Never touches HP meals (silverfin_chowder), bound/favorite items, quest-reserved items, or non-energy items.
        """
        eco = self.config.economy
        used, cap = self._bag_used_and_cap(char)
        if (cap - used) >= 2:
            return char, False
        max_e = int(getattr(eco, "bag_consume_energy_meal_max_energy", 999) or 999)
        cur_energy = int(char.get("energy") or 0)
        if cur_energy >= max_e:
            return char, False
        quest_reserved = market_rules.active_quest_reserved_defs(
            char.get("questProgress"), self.catalog.quests, self.catalog.recipes
        )
        target_item: Optional[dict[str, Any]] = None
        target_def = ""
        target_qty = 0
        for item in char.get("inventory") or []:
            if not isinstance(item, dict) or item.get("equipped"):
                continue
            inst_id = str(item.get("id") or "").strip()
            did = str(item.get("definitionId") or item.get("itemId") or "").strip()
            if not inst_id or not did or did in quest_reserved:
                continue
            idef = self.catalog.items.get(did) or {}
            if str(idef.get("type") or "").lower() != "consumable":
                continue
            if item.get("bound") or idef.get("bound") or item.get("favorite"):
                continue
            eff = idef.get("consumableEffect") if isinstance(idef.get("consumableEffect"), dict) else {}
            if str(eff.get("type") or "").lower() != "energy":
                continue
            qty = int(item.get("quantity") if item.get("quantity") is not None else 1)
            if 1 <= qty <= 5:
                if target_item is None or qty < target_qty:
                    target_item = item
                    target_def = did
                    target_qty = qty
        if not target_item:
            return char, False

        consumed = 0
        inst_id = str(target_item["id"])
        for _ in range(target_qty):
            if int(char.get("energy") or 0) >= max_e:
                break
            self.scheduler.sleep_human(multiplier=0.35)
            try:
                res = self.client.use_consumable(char_id, inst_id)
                consumed += 1
                if isinstance(res, dict) and ("inventory" in res or "character" in res):
                    char = self._hydrate_char(res.get("character") if isinstance(res.get("character"), dict) else res)
                else:
                    char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(char)
            except Exception as exc:
                self.logger.emit(
                    "bag_space_energy_meal_skipped", level="INFO",
                    char_id=char_id, def_id=target_def, consumed=consumed, error=str(exc)[:160],
                )
                break
        used_after, cap_after = self._bag_used_and_cap(char)
        freed = used_after < used
        if consumed > 0:
            self.logger.emit(
                "bag_space_energy_meal_consumed",
                char_id=char_id,
                def_id=target_def,
                consumed=consumed,
                freed_slot=freed,
                bag_used=used_after,
                bag_cap=cap_after,
                energy=int(char.get("energy") or 0),
            )
        return char, freed

    def _consolidate_bank_slots_if_tight(
        self, char: dict[str, Any], char_id: str, *, already_at_bank: bool = False
    ) -> tuple[dict[str, Any], int, bool]:
        """When Account Bank is at/below slot reserve, pull safe zero-slot-merge or liquid stacks to free Bank slots."""
        eco = self.config.economy
        cid = str(char_id)
        used, cap = self._bag_used_and_cap(char)
        free_bag = max(0, cap - used)
        min_free = max(2, int(getattr(eco, "bag_bank_consolidate_min_free_bag", 2)))
        if free_bag < min_free:
            return char, 0, False

        hub = str(eco.town_hub_map)
        did_move = False
        if not already_at_bank:
            # Only make a separate Bank walk if cached Bank snapshot already looks tight
            if self._bank_items_cache is None:
                return char, 0, False
            cached_used = sum(1 for it in self._bank_items_cache if isinstance(it, dict) and not it.get("equipped"))
            cached_bank_cap = int(self._bank_capacity_cache or 20)
            reserve_cfg = max(1, int(getattr(eco, "bag_overflow_bank_reserve_slots", 2)))
            if (cached_bank_cap - cached_used) > reserve_cfg:
                return char, 0, False
            svc = self.catalog.find_service("dawnglass-bank", preferred_maps=[hub])
            if not (svc and svc[0] and isinstance(svc[1].get("approach"), dict) and "x" in svc[1]["approach"] and "y" in svc[1]["approach"]):
                return char, 0, False
            bank_map = str(svc[0])
            if str(char.get("currentMapId") or "") != bank_map:
                return char, 0, False
            try:
                mdef_bank = self.catalog.maps.get(bank_map) or {}
                self.client.move_to_position(
                    cid,
                    svc[1]["approach"],
                    current_pos=char.get("position"),
                    map_width=int(mdef_bank.get("width", 24)),
                    map_height=int(mdef_bank.get("height", 24)),
                    blocked_positions=self._map_blocked_positions(bank_map),
                    blocked_edges=self.catalog.map_blocked_edges(bank_map),
                )
                did_move = True
                self.scheduler.sleep_human()
            except Exception:
                return char, 0, did_move

        try:
            bank = self.client.get_bank(cid)
        except Exception:
            if did_move:
                try:
                    char = self._hydrate_char(self.client.get_character(cid))
                    self._persist_char_state(char)
                except Exception:
                    pass
            return char, 0, did_move

        if not isinstance(bank, dict) or not int(bank.get("capacity") or 0):
            return char, 0, did_move
        bank_cap = int(bank["capacity"])
        bank_items = self._update_bank_snapshot(bank)
        bank_used = sum(1 for it in bank_items if isinstance(it, dict) and not it.get("equipped"))
        bank_free = max(0, bank_cap - bank_used)
        reserve = max(1, int(getattr(eco, "bag_overflow_bank_reserve_slots", 2)))
        if bank_free > reserve:
            if did_move:
                char = self._hydrate_char(self.client.get_character(cid))
                self._persist_char_state(char)
            return char, 0, did_move

        active_counts: dict[str, int] = {}
        for meta in (self.market_state.data.get("listing_meta") or {}).values():
            if isinstance(meta, dict):
                d_m = str(meta.get("def_id") or "")
                if d_m:
                    active_counts[d_m] = active_counts.get(d_m, 0) + 1

        plan = market_rules.select_bank_consolidation_withdrawals(
            char,
            bank_items,
            self.catalog.items,
            eco,
            bag_used=used,
            bag_cap=cap,
            price_cache=self.market_state.data.get("price_cache"),
            active_counts_by_def=active_counts,
        )
        if not plan:
            if did_move:
                char = self._hydrate_char(self.client.get_character(cid))
                self._persist_char_state(char)
            return char, 0, did_move

        withdrawn = 0
        for step in plan:
            self.scheduler.sleep_human()
            try:
                res = self.client.bank_move_item(cid, step["item_id"], "withdraw", int(step["quantity"]))
                withdrawn += 1
                if isinstance(res, dict) and isinstance(res.get("bank"), dict):
                    self._update_bank_snapshot(res["bank"])
                if step.get("frees_bank_slot"):
                    self._bag_overflow_bank_skip_until.clear()
                self.logger.emit(
                    "bank_slot_consolidated",
                    char_id=cid,
                    def_id=step["def_id"],
                    quantity=int(step["quantity"]),
                    mode=step["mode"],
                    frees_bank_slot=bool(step.get("frees_bank_slot")),
                )
            except Exception as exc:
                self.logger.emit(
                    "bank_slot_consolidate_failed", level="INFO",
                    char_id=cid, def_id=step["def_id"], error=str(exc)[:180],
                )
                break
        if withdrawn > 0 or did_move:
            char = self._hydrate_char(self.client.get_character(cid))
            self._persist_char_state(char)
        return char, withdrawn, did_move

    def _deposit_specific_defs_to_bank(
        self, char: dict[str, Any], char_id: str, target_defs: set[str], *, already_at_bank: bool = False
    ) -> tuple[dict[str, Any], int, bool]:
        """Deposit specific safe resource defs into existing Bank stacks (0 new Bank slots)."""
        if not target_defs:
            return char, 0, False
        eco = self.config.economy
        cid = str(char_id)
        hub = str(eco.town_hub_map)
        did_move = False
        if not already_at_bank:
            svc = self.catalog.find_service("dawnglass-bank", preferred_maps=[hub])
            if not (svc and svc[0] and isinstance(svc[1].get("approach"), dict) and "x" in svc[1]["approach"] and "y" in svc[1]["approach"]):
                return char, 0, False
            bank_map = str(svc[0])
            if str(char.get("currentMapId") or "") != bank_map:
                return char, 0, False
            try:
                mdef_bank = self.catalog.maps.get(bank_map) or {}
                self.client.move_to_position(
                    cid,
                    svc[1]["approach"],
                    current_pos=char.get("position"),
                    map_width=int(mdef_bank.get("width", 24)),
                    map_height=int(mdef_bank.get("height", 24)),
                    blocked_positions=self._map_blocked_positions(bank_map),
                    blocked_edges=self.catalog.map_blocked_edges(bank_map),
                )
                did_move = True
                self.scheduler.sleep_human()
            except Exception:
                return char, 0, did_move

        try:
            bank = self.client.get_bank(cid)
        except Exception:
            if did_move:
                char = self._hydrate_char(self.client.get_character(cid))
                self._persist_char_state(char)
            return char, 0, did_move
        if not isinstance(bank, dict) or not int(bank.get("capacity") or 0):
            if did_move:
                char = self._hydrate_char(self.client.get_character(cid))
                self._persist_char_state(char)
            return char, 0, did_move

        bank_items = self._update_bank_snapshot(bank)
        stack_cap = max(1, int(getattr(eco, "memory_dust_cap", 999) or 999))
        bank_qty_by_def: dict[str, int] = {}
        for bi in bank_items:
            if isinstance(bi, dict) and not bi.get("equipped"):
                bdef = dungeon_rules.item_def_id(bi)
                if bdef:
                    q = bi.get("quantity")
                    bank_qty_by_def[bdef] = bank_qty_by_def.get(bdef, 0) + (1 if q is None else int(q))

        quest_reserved = market_rules.active_quest_reserved_defs(
            char.get("questProgress"), self.catalog.quests, self.catalog.recipes
        )
        moved = 0
        for item in list(char.get("inventory") or []):
            if not isinstance(item, dict) or item.get("equipped"):
                continue
            did = str(item.get("definitionId") or item.get("itemId") or "").strip()
            inst_id = str(item.get("id") or "").strip()
            if not inst_id or did not in target_defs:
                continue
            idef = self.catalog.items.get(did) or {}
            if market_rules.is_never_sell(item, idef, reserved_defs=quest_reserved):
                continue
            if self._is_dungeon_key_def(did, idef) or did == "memory_dust":
                continue
            if str(idef.get("type") or "").lower() != "resource":
                continue
            qty = int(item.get("quantity") if item.get("quantity") is not None else 1)
            existing_b = bank_qty_by_def.get(did, 0)
            if existing_b <= 0 or existing_b + qty > stack_cap:
                continue
            self.scheduler.sleep_human()
            try:
                res = self.client.bank_move_item(cid, inst_id, "deposit", qty)
                moved += 1
                bank_qty_by_def[did] = existing_b + qty
                if isinstance(res, dict) and isinstance(res.get("bank"), dict):
                    self._update_bank_snapshot(res["bank"])
                self.logger.emit(
                    "recovery_merged_to_bank",
                    char_id=cid,
                    item_id=inst_id,
                    def_id=did,
                    quantity=qty,
                )
            except Exception as exc:
                self.logger.emit(
                    "bag_overflow_bank_deposit_failed", level="WARN",
                    char_id=cid, item_id=inst_id, def_id=did, error=str(exc)[:200],
                )
                break
        if moved > 0 or did_move:
            char = self._hydrate_char(self.client.get_character(cid))
            self._persist_char_state(char)
        return char, moved, did_move

    def _emit_recoveries_skipped_throttled(
        self,
        *,
        char_id: str,
        recoveries: int,
        bag_used: int,
        bag_cap: int,
        reason: str = "bag_full",
        error: Optional[str] = None,
    ) -> bool:
        """Emit WARN `market_recoveries_skipped_bag_full` once per interval or state change.

        Returns True when suppressed (throttled), False when emitted.
        """
        cid = str(char_id)
        interval = max(60, int(getattr(self.config.economy, "market_recoveries_warn_interval_s", 1800)))
        sig = (int(bag_used), int(bag_cap), str(reason))
        now_mono = time.monotonic()
        prev = self._last_recoveries_skip_warn.get(cid)
        if prev is not None:
            prev_at, prev_sig = prev
            if prev_sig == sig and (now_mono - prev_at) < interval:
                return True
        self._last_recoveries_skip_warn[cid] = (now_mono, sig)
        payload: dict[str, Any] = {
            "char_id": cid,
            "recoveries": int(recoveries),
            "bag_used": int(bag_used),
            "bag_cap": int(bag_cap),
            "reason": str(reason),
        }
        if error:
            payload["error"] = str(error)[:200]
        self.logger.emit("market_recoveries_skipped_bag_full", level="WARN", **payload)
        return False

    def _clear_recoveries_skip_warn(self, char_id: str) -> None:
        self._last_recoveries_skip_warn.pop(str(char_id), None)

    def _free_bag_slots_to_bank(
        self,
        char: dict[str, Any],
        char_id: str,
        *,
        target_free_slots: int,
        already_at_bank: bool = False,
        active_listing_item_ids: Optional[set[str]] = None,
        craft_reserved_defs: Optional[set[str]] = None,
    ) -> tuple[int, bool]:
        """Safely deposit non-essential resources into Account Bank to free bag slots (main & alt).

        Returns `(moved_count, moved_to_bank_pos)` so callers know whether character moved to bank.
        """
        eco = self.config.economy
        cid = str(char_id)
        used, cap = self._bag_used_and_cap(char)
        free_bag = max(0, cap - used)
        max_moves = max(1, int(getattr(eco, "bag_overflow_max_moves_per_cycle", 5)))
        needed = max(0, int(target_free_slots) - free_bag)
        limit = min(max_moves, needed)
        if limit <= 0:
            return 0, False
        if self._bag_overflow_on_cooldown(cid, used):
            return 0, False

        listing_ids = (
            active_listing_item_ids
            if active_listing_item_ids is not None
            else self._active_listing_item_ids(cid)
        )
        pre_cands = self._bag_overflow_candidates(
            char,
            cid,
            active_listing_item_ids=listing_ids,
            craft_reserved_defs=craft_reserved_defs,
        )
        if not pre_cands:
            return 0, False

        hub = str(eco.town_hub_map)
        did_move = False
        if not already_at_bank:
            svc = self.catalog.find_service("dawnglass-bank", preferred_maps=[hub])
            if not (
                svc
                and svc[0]
                and isinstance(svc[1].get("approach"), dict)
                and "x" in svc[1]["approach"]
                and "y" in svc[1]["approach"]
            ):
                return 0, False
            bank_map = str(svc[0])
            try:
                if str(char.get("currentMapId") or "") != bank_map:
                    char = self._travel_to_hub_and_refresh(char, bank_map)
                    self._persist_char_state(char)
                if str(char.get("currentMapId") or "") != bank_map:
                    raise RuntimeError(f"Not on bank map {bank_map} (current={char.get('currentMapId')})")
                mdef_bank = self.catalog.maps.get(bank_map) or {}
                self.client.move_to_position(
                    cid,
                    svc[1]["approach"],
                    current_pos=char.get("position"),
                    map_width=int(mdef_bank.get("width", 24)),
                    map_height=int(mdef_bank.get("height", 24)),
                    blocked_positions=self._map_blocked_positions(bank_map),
                    blocked_edges=self.catalog.map_blocked_edges(bank_map),
                )
                did_move = True
                self.scheduler.sleep_human()
            except Exception as exc:
                self.logger.emit(
                    "bag_overflow_bank_skipped", level="WARN", char_id=cid,
                    reason="bank_move_failed", error=str(exc)[:200],
                )
                return 0, did_move

        try:
            bank = self.client.get_bank(cid)
        except Exception as exc:
            self.logger.emit(
                "bag_overflow_bank_skipped", level="WARN", char_id=cid,
                reason="get_bank_failed", error=str(exc)[:200],
            )
            return 0, did_move

        if (
            not isinstance(bank, dict)
            or bank.get("capacity") is None
            or int(bank.get("capacity") or 0) <= 0
            or not isinstance(bank.get("items"), (list, dict))
        ):
            self._bag_overflow_bank_skip_until[cid] = (
                time.time() + max(60, int(eco.town_hub_min_interval_s)),
                used,
            )
            self.logger.emit(
                "bag_overflow_bank_skipped", level="WARN", char_id=cid,
                reason="unknown_bank_capacity",
            )
            return 0, did_move

        bank_cap = int(bank["capacity"])
        bank_items_list = self._update_bank_snapshot(bank)
        bank_used = sum(1 for it in bank_items_list if not (isinstance(it, dict) and it.get("equipped")))
        bank_free = max(0, bank_cap - bank_used)
        reserve = max(1, int(getattr(eco, "bag_overflow_bank_reserve_slots", 2)))
        stack_cap = max(1, int(getattr(eco, "memory_dust_cap", 999) or 999))

        bank_qty_by_def: dict[str, int] = {}
        for bi in bank_items_list:
            if not isinstance(bi, dict):
                continue
            bdef = str(bi.get("definitionId") or bi.get("itemId") or "")
            if bdef:
                bank_qty_by_def[bdef] = bank_qty_by_def.get(bdef, 0) + int(
                    bi.get("quantity") if bi.get("quantity") is not None else 1
                )

        cands = self._bag_overflow_candidates(
            char,
            cid,
            active_listing_item_ids=listing_ids,
            craft_reserved_defs=craft_reserved_defs,
            bank_qty_by_def=bank_qty_by_def,
        )
        moved = 0
        skipped_for_reserve = False
        for cand in cands:
            if moved >= limit or free_bag >= int(target_free_slots):
                break
            # Defense-in-depth: never deposit dungeon keys via bag-overflow banking
            if self._is_dungeon_key_def(cand.definition_id, self.catalog.items.get(cand.definition_id)):
                continue
            qty = int(cand.quantity)
            existing_bank_qty = bank_qty_by_def.get(cand.definition_id, 0)
            merges_existing = existing_bank_qty > 0
            if merges_existing:
                if existing_bank_qty + qty > stack_cap:
                    continue
            else:
                if qty > stack_cap:
                    continue
                if bank_free <= reserve:
                    skipped_for_reserve = True
                    continue
            self.scheduler.sleep_human()
            try:
                res = self.client.bank_move_item(cid, cand.item_id, "deposit", qty)
                moved += 1
                free_bag += 1
                bank_qty_by_def[cand.definition_id] = existing_bank_qty + qty
                if isinstance(res, dict) and isinstance(res.get("bank"), dict):
                    rb = res["bank"]
                    self._update_bank_snapshot(rb)
                    rcap = int(rb.get("capacity") or bank_cap)
                    ritems = rb.get("items")
                    if isinstance(ritems, list):
                        bank_free = max(
                            0,
                            rcap - sum(1 for it in ritems if not (isinstance(it, dict) and it.get("equipped"))),
                        )
                    elif not merges_existing:
                        bank_free = max(0, bank_free - 1)
                elif not merges_existing:
                    bank_free = max(0, bank_free - 1)
                self.logger.emit(
                    "bag_overflow_bank_deposited",
                    char_id=cid,
                    item_id=cand.item_id,
                    def_id=cand.definition_id,
                    quantity=qty,
                    merged=merges_existing,
                    bank_free_after=bank_free,
                )
            except Exception as exc:
                self.logger.emit(
                    "bag_overflow_bank_deposit_failed", level="WARN",
                    char_id=cid, item_id=cand.item_id, def_id=cand.definition_id, error=str(exc)[:200],
                )
                break

        if moved > 0:
            self._bag_overflow_bank_skip_until.pop(cid, None)
            self.logger.emit(
                "bag_overflow_bank_freed",
                char_id=cid,
                moved=moved,
                bank_free_after=bank_free,
            )
        else:
            self._bag_overflow_bank_skip_until[cid] = (
                time.time() + max(60, int(eco.town_hub_min_interval_s)),
                used,
            )
            self.logger.emit(
                "bag_overflow_bank_skipped",
                char_id=cid,
                reason="bank_slots_reserved" if (skipped_for_reserve or bank_free <= reserve) else "no_eligible_candidates",
                bank_free=bank_free,
                reserve=reserve,
            )
        return moved, did_move

    def _prepare_bag_space_for_recoveries(
        self,
        char: dict[str, Any],
        char_id: str,
        primary_element: str,
        *,
        recoveries_count: int,
        market_map: str,
        market_approach: dict[str, Any],
    ) -> dict[str, Any]:
        """Try to free bag slots (Bank deposit first, then Smithy dismantle fallback) before collecting recoveries."""
        eco = self.config.economy
        cid = str(char_id)
        max_moves = max(1, int(getattr(eco, "bag_overflow_max_moves_per_cycle", 5)))
        cfg_target = max(2, int(getattr(eco, "bag_overflow_target_free_slots", 4)))
        target_free = min(max_moves, max(2, min(int(recoveries_count), cfg_target)))

        raw_listings: list[dict[str, Any]] = []
        try:
            raw_listings = self.client.market_listings(cid) or []
        except Exception:
            raw_listings = []
        listing_ids = self._active_listing_item_ids(cid, raw_listings)

        did_move_away = False
        try:
            moved, moved_bank = self._free_bag_slots_to_bank(
                char,
                cid,
                target_free_slots=target_free,
                already_at_bank=False,
                active_listing_item_ids=listing_ids,
            )
            if moved_bank:
                did_move_away = True
            # V2.4: ALWAYS refresh char when moved_bank is True (even if moved == 0!) so
            # char["position"] never stays stale at dawnglass-market while standing at Bank!
            if moved > 0 or moved_bank:
                char = self._hydrate_char(self.client.get_character(cid))
                self._persist_char_state(char)
        except Exception as exc:
            self.logger.emit(
                "bag_overflow_bank_skipped", level="WARN", char_id=cid,
                reason="bank_exception", error=str(exc)[:200],
            )

        # V2.4 Fallback 1: consume small out-of-combat Energy consumable stack (e.g. silverfin_broth) to free 1 slot
        used, cap = self._bag_used_and_cap(char)
        if (cap - used) < 2:
            char, _ = self._consume_energy_meal_for_bag_space(char, cid)

        # Fallback 2: if Bank could not free enough slots, try Smithy dismantle on eligible junk equipment
        used, cap = self._bag_used_and_cap(char)
        if (cap - used) < 2:
            now = int(time.time())
            cooldown_until = int(self.state.data.get("smithy_cooldown_until") or 0)
            if now >= cooldown_until:
                cands = self._pending_dismantle(char, primary_element)
                if cands:
                    try:
                        dres = self._dismantle_batch_at_smithy(char, cands)
                        if dres.get("done") or str(char.get("currentMapId") or "") != market_map:
                            did_move_away = True
                        char = self._hydrate_char(self.client.get_character(cid))
                        self._persist_char_state(char)
                    except Exception as exc:
                        self.logger.emit(
                            "recoveries_dismantle_fallback_failed", level="WARN",
                            char_id=cid, error=str(exc)[:200],
                        )

        # Return to dawnglass-market if we moved away to Bank or Smithy (or are no longer near Market)
        if did_move_away or not self._is_near_pos(char, market_map, market_approach, max_dist=1):
            try:
                if str(char.get("currentMapId") or "") != market_map:
                    char = self._travel_to_hub_and_refresh(char, market_map)
                    self._persist_char_state(char)
                if str(char.get("currentMapId") or "") == market_map and isinstance(market_approach, dict) and "x" in market_approach and "y" in market_approach:
                    mdef_mkt = self.catalog.maps.get(market_map) or {}
                    self.client.move_to_position(
                        cid,
                        market_approach,
                        current_pos=char.get("position"),
                        map_width=int(mdef_mkt.get("width", 24)),
                        map_height=int(mdef_mkt.get("height", 24)),
                        blocked_positions=self._map_blocked_positions(market_map),
                        blocked_edges=self.catalog.map_blocked_edges(market_map),
                        force_move=not self._is_near_pos(char, market_map, market_approach, max_dist=0),
                    )
                    self.scheduler.sleep_human()
                    char = self._hydrate_char(self.client.get_character(cid))
                    self._persist_char_state(char)
            except Exception as exc:
                self.logger.emit(
                    "market_return_move_failed", level="WARN", char_id=cid, error=str(exc)[:200],
                )
        return char

    def _ensure_character(self) -> dict[str, Any]:
        if self._session_selected and self._session_char_id and isinstance(self._session_char_entry, dict):
            return self._session_char_entry
        chars = self.client.list_characters()
        if chars:
            if self._session_char_id:
                for c in chars:
                    if str(c.get("id")) == str(self._session_char_id):
                        return c
                if isinstance(self._session_char_entry, dict):
                    return self._session_char_entry
            # Prefer Farstrider primary character
            farstriders = [c for c in chars if c.get("classId") == self.config.economy.primary_class]
            chosen = farstriders[0] if farstriders else chars[0]
            self.state.update(
                active_character_id=chosen["id"],
                active_character_name=chosen.get("name"),
                last_level=chosen.get("level"),
                last_gold=chosen.get("gold"),
            )
            return chosen

        # Create primary Farstrider character
        for candidate_name in self.config.economy.default_character_names:
            try:
                self.scheduler.sleep_human()
                created = self.client.create_character(
                    name=candidate_name,
                    class_id=self.config.economy.primary_class,
                )
                self.logger.emit(
                    "character_created",
                    character_id=created.get("id"),
                    name=candidate_name,
                    class_id=self.config.economy.primary_class,
                )
                cid = str(created.get("id") or "")
                if cid:
                    if not self.account_state.data.get("main_character_id"):
                        self.account_state.update(main_character_id=cid)
                    self._record_daily_session(cid)
                    self._session_selected = True
                    self._session_char_id = cid
                    self._session_char_entry = created
                self.state.update(
                    active_character_id=created.get("id"),
                    active_character_name=candidate_name,
                    last_level=created.get("level", 1),
                    last_gold=created.get("gold", 0),
                )
                return created
            except Exception as exc:
                self.logger.emit("character_create_retry", level="WARN", name=candidate_name, error=str(exc))
        raise RuntimeError("Could not create a Farstrider character with any candidate name")

    def _hydrate_char(self, char: dict[str, Any]) -> dict[str, Any]:
        """Ensure `quests`, `completedQuestIds`, `activeQuestIds`, `maxHp` are populated."""
        out = dict(char)
        if out.get("quests") is None and out.get("questProgress") is not None:
            out["quests"] = self.catalog.hydrate_quests(out["questProgress"])
        quests = out.get("quests") or []
        if "completedQuestIds" not in out:
            out["completedQuestIds"] = [q["id"] for q in quests if q.get("status") == "complete"]
        if "activeQuestIds" not in out:
            out["activeQuestIds"] = [q["id"] for q in quests if q.get("status") in ("active", "return")]
        derived = out.get("derivedStats") or {}
        if "maxHp" not in out and "maxHp" in derived:
            out["maxHp"] = int(derived["maxHp"])
        return out

    def _persist_char_state(self, char: dict[str, Any], **extra: Any) -> None:
        max_hp = int((char.get("derivedStats") or {}).get("maxHp", char.get("maxHp", 115)))
        prof_levels: dict[str, int] = {}
        profs = char.get("professions")
        if isinstance(profs, dict):
            for pid, pval in profs.items():
                if isinstance(pval, dict):
                    prof_levels[str(pid)] = int(pval.get("level") or 1)
        elif isinstance(profs, list):
            for pval in profs:
                if isinstance(pval, dict) and pval.get("id"):
                    prof_levels[str(pval["id"])] = int(pval.get("level") or 1)
        update_fields: dict[str, Any] = dict(
            account_email=self.client.creds.email,
            wallet_address=self.client.creds.wallet_address or self.config.expected_wallet_address,
            auth_mode=self.config.auth_mode,
            session_file=str(self.config.session_path),
            registration_status=self.client.creds.registration_status,
            active_character_id=char.get("id"),
            active_character_name=char.get("name"),
            last_map_id=str(char.get("currentMapId", "LW-H0")),
            last_level=int(char.get("level", 1)),
            last_xp=int(char.get("xp", 0)),
            last_hp=int(char.get("hp", max_hp)),
            last_max_hp=max_hp,
            last_gold=int(char.get("gold", 0)),
            last_energy=int(char.get("energy", 1000)),
            tracked_quest_id=char.get("trackedQuestId"),
        )
        if prof_levels:
            update_fields["profession_levels"] = prof_levels
        update_fields.update(extra)
        self.state.update(**update_fields)
        self._save_active_char_state()

    @staticmethod
    def _cmd_key(cmd: dict[str, Any]) -> str:
        ctype = cmd.get("type", "")
        if ctype == "battle.move":
            d = cmd.get("destination") or {}
            return f"move:{d.get('x')},{d.get('y')}"
        if ctype == "battle.cast":
            return f"cast:{cmd.get('spellId')}:{cmd.get('targetUnitId')}"
        return ctype

    @staticmethod
    def _is_battle_ownership_error(exc: Exception) -> bool:
        if isinstance(exc, ApiHttpError):
            code_up = (exc.code or "").upper()
            if "BATTLE_UNIT_OWNERSHIP" in code_up:
                return True
            msg_low = str(exc).lower()
            if exc.status == 403 and (
                "battle_unit_ownership" in msg_low or "only control your own unit" in msg_low
            ):
                return True
        return "BATTLE_UNIT_OWNERSHIP" in str(exc).upper()

    @staticmethod
    def _battle_identity_sig(battle: Optional[dict[str, Any]]) -> str:
        if not isinstance(battle, dict):
            return ""
        bid = str(battle.get("battleId") or battle.get("id") or "")
        units = battle.get("units") or {}
        ukeys = ",".join(sorted(str(k) for k in units.keys())) if isinstance(units, dict) else ""
        return f"{bid}|{ukeys}"

    def _mark_stale_battle(self, char_id: str, battle: Optional[dict[str, Any]], ttl_s: float = 120.0) -> None:
        sig = self._battle_identity_sig(battle)
        self._stale_battle_skip_until[str(char_id)] = (sig, time.monotonic() + max(5.0, float(ttl_s)))

    def _is_stale_battle_skipped(self, char_id: str, battle: Optional[dict[str, Any]]) -> bool:
        rec = self._stale_battle_skip_until.get(str(char_id))
        if not rec:
            return False
        sig, until = rec
        if time.monotonic() >= until:
            self._stale_battle_skip_until.pop(str(char_id), None)
            return False
        cur_sig = self._battle_identity_sig(battle)
        if sig and cur_sig and cur_sig != sig:
            # Battle changed -> clear stale marker
            self._stale_battle_skip_until.pop(str(char_id), None)
            return False
        return True

    @classmethod
    def _battle_abort_keys(cls, battle: Optional[dict[str, Any]]) -> list[str]:
        """Return stable persistent keys identifying a battle snapshot for terminal-abort tracking."""
        if not isinstance(battle, dict):
            return []
        keys: list[str] = []
        bid = str(battle.get("battleId") or battle.get("id") or "").strip()
        if bid:
            keys.append(f"bid:{bid}")
        sig = cls._battle_identity_sig(battle)
        if sig and sig != "|":
            keys.append(f"bsig:{sig}")
        return keys

    def _record_aborted_battle(
        self,
        char_id: str,
        battle: Optional[dict[str, Any]],
        reason: str = "turn_limit",
        *,
        ttl_s: Optional[int] = None,
        now: Optional[int] = None,
    ) -> list[str]:
        """Persist an aborted battle as terminal per-char so it is never resumed across sessions/breaks."""
        keys = self._battle_abort_keys(battle)
        if not keys:
            return []
        now_ts = int(time.time()) if now is None else int(now)
        cd_s = max(
            60,
            int(ttl_s if ttl_s is not None else getattr(self.config.combat, "aborted_battle_cooldown_s", 10800)),
        )
        expire_ts = now_ts + cd_s
        raw = self.state.data.get("aborted_battles_until")
        active: dict[str, int] = {}
        if isinstance(raw, dict):
            for k, v in raw.items():
                try:
                    if int(v) > now_ts:
                        active[str(k)] = int(v)
                except (TypeError, ValueError):
                    continue
        for k in keys:
            active[k] = expire_ts
        self.state.update(aborted_battles_until=active)
        self._save_active_char_state()
        self._stale_battle_skip_until.pop(str(char_id), None)
        return keys

    def _is_aborted_battle(
        self,
        char_id: str,
        battle: Optional[dict[str, Any]],
        *,
        now: Optional[int] = None,
    ) -> bool:
        """Return True if `battle` was previously aborted for the active character and TTL has not expired."""
        raw = self.state.data.get("aborted_battles_until")
        if not isinstance(raw, dict) or not raw:
            return False
        now_ts = int(time.time()) if now is None else int(now)
        active: dict[str, int] = {}
        changed = False
        for k, v in raw.items():
            try:
                until = int(v)
            except (TypeError, ValueError):
                changed = True
                continue
            if until > now_ts:
                active[str(k)] = until
            else:
                changed = True
        if changed:
            self.state.update(aborted_battles_until=active)
            self._save_active_char_state()
        if not active:
            return False
        return any(k in active for k in self._battle_abort_keys(battle))

    @staticmethod
    def _is_battle_completed(battle: Optional[dict[str, Any]]) -> bool:
        if not isinstance(battle, dict):
            return False
        return str(battle.get("phase") or "").upper() == "COMPLETED" or battle.get("winner") is not None

    @staticmethod
    def _is_not_your_turn_error(exc: Exception) -> bool:
        low = str(exc).lower()
        return "not_your_turn" in low or "not your turn" in low

    @classmethod
    def _is_surrender_422_error(cls, exc: Exception) -> bool:
        if cls._is_not_your_turn_error(exc):
            return True
        return isinstance(exc, ApiHttpError) and exc.status == 422

    @staticmethod
    def _is_finish_current_battle_error(exc: Exception) -> bool:
        low = str(exc).lower()
        return "finish your current battle" in low or "already in battle" in low

    def _clear_aborted_battle_record(self, char_id: str, battle: Optional[dict[str, Any]]) -> None:
        """Remove `battle` keys from persistent `aborted_battles_until` once resolved on server."""
        keys = set(self._battle_abort_keys(battle))
        if not keys:
            return
        raw = self.state.data.get("aborted_battles_until")
        if not isinstance(raw, dict) or not raw:
            return
        updated = {k: v for k, v in raw.items() if k not in keys}
        if len(updated) != len(raw):
            self.state.update(aborted_battles_until=updated)
            self._save_active_char_state()

    def _get_server_active_battle(self, char_id: str) -> Optional[dict[str, Any]]:
        """Query authoritative server battle state; return active battle dict or None if no active battle."""
        try:
            battle = self.client.get_battle(char_id)
        except ApiHttpError as exc:
            if exc.status == 404:
                return None
            self.logger.emit("check_active_battle_warn", level="WARN", char_id=char_id, error=str(exc)[:240])
            return None
        except Exception:
            return None
        if isinstance(battle, dict) and not self._is_battle_completed(battle):
            return battle
        return None

    def _safe_leave_dungeon(self, char_id: str, dungeon_id: str, *, map_id: str = "") -> tuple[bool, str]:
        """Leave dungeon ONLY when server confirms no active battle is running."""
        active_b = self._get_server_active_battle(char_id)
        if active_b is not None:
            self.logger.emit(
                "dungeon_leave_blocked_active_battle",
                level="INFO",
                char_id=char_id,
                dungeon=dungeon_id,
                map_id=map_id or None,
                battle_id=active_b.get("battleId") or active_b.get("id"),
                phase=active_b.get("phase"),
            )
            return False, "active_battle"
        try:
            self.client.leave_dungeon(char_id)
            return True, "left"
        except Exception as exc:
            if self._is_finish_current_battle_error(exc):
                self.logger.emit(
                    "dungeon_leave_blocked_active_battle",
                    level="INFO",
                    char_id=char_id,
                    dungeon=dungeon_id,
                    map_id=map_id or None,
                    error=str(exc)[:200],
                )
                return False, "active_battle"
            self.logger.emit(
                "dungeon_leave_failed",
                level="WARN",
                char_id=char_id,
                dungeon=dungeon_id,
                error=str(exc)[:200],
            )
            return False, "leave_failed"

    def _reconcile_active_battle(
        self,
        char_id: str,
        primary_elem: str,
        attrs: dict[str, int],
        *,
        active_battle: dict[str, Any],
        in_dungeon: bool = False,
        cur_map: str = "",
        priority_monsters: Optional[list[str]] = None,
    ) -> dict[str, Any]:
        """Bounded reconciliation of a server-active battle before any dungeon/leave/start action."""
        bid = str(active_battle.get("battleId") or active_battle.get("id") or cur_map or "active")
        bkey = (str(char_id), bid)
        max_attempts = max(1, int(getattr(self.config.combat, "battle_reconcile_max_attempts", 3)))
        attempts_so_far = int(self._battle_reconcile_attempts.get(bkey, 0))

        if attempts_so_far >= max_attempts:
            fresh = self._get_server_active_battle(char_id)
            if fresh is None:
                self._battle_reconcile_attempts.pop(bkey, None)
                self._battle_reconcile_warned.discard(bkey)
                self._clear_aborted_battle_record(char_id, active_battle)
                return {"status": "cleared_on_server", "server_active": False, "battle_id": bid}
            lvl = "INFO" if bkey in self._battle_reconcile_warned else "WARN"
            self.logger.emit(
                "active_battle_reconcile_backoff",
                level=lvl,
                char_id=char_id,
                battle_id=bid,
                attempts=attempts_so_far,
                max_attempts=max_attempts,
                in_dungeon=in_dungeon,
                phase=fresh.get("phase"),
            )
            self._battle_reconcile_warned.add(bkey)
            # Reset attempt window so after bounded backoff a fresh retry round can run
            self._battle_reconcile_attempts[bkey] = 0
            return {
                "status": "active_battle_backoff",
                "action": "active_battle_backoff",
                "server_active": True,
                "attempts": attempts_so_far,
                "battle_id": bid,
                "phase": fresh.get("phase"),
                "reason": "Server battle still active after bounded reconcile attempts",
            }

        prev_prio = self._battle_priority_monsters
        if priority_monsters is not None:
            self._battle_priority_monsters = list(priority_monsters)
        try:
            res = self._run_battle_to_completion(
                char_id, primary_elem, attrs, initial_battle=active_battle
            )
        finally:
            self._battle_priority_monsters = prev_prio

        if self._is_battle_completed(res) or res.get("server_completed"):
            self._battle_reconcile_attempts.pop(bkey, None)
            self._battle_reconcile_warned.discard(bkey)
            if str(res.get("winner") or "").lower() == "player":
                self._clear_aborted_battle_record(char_id, active_battle)
            return res

        if res.get("server_active") or str(res.get("status") or "").lower() in (
            "active_battle_pending",
            "active_battle_backoff",
        ):
            attempts_now = attempts_so_far + 1
            self._battle_reconcile_attempts[bkey] = attempts_now
            out = dict(res)
            out["server_active"] = True
            out["attempts"] = attempts_now
            if attempts_now >= max_attempts:
                lvl = "INFO" if bkey in self._battle_reconcile_warned else "WARN"
                self.logger.emit(
                    "active_battle_reconcile_exhausted",
                    level=lvl,
                    char_id=char_id,
                    battle_id=bid,
                    attempts=attempts_now,
                    max_attempts=max_attempts,
                    in_dungeon=in_dungeon,
                    phase=out.get("phase"),
                )
                self._battle_reconcile_warned.add(bkey)
                out["status"] = "active_battle_backoff"
                out["reason"] = "Server battle still active after bounded reconcile attempts"
            else:
                self.logger.emit(
                    "active_battle_reconcile_pending",
                    level="INFO",
                    char_id=char_id,
                    battle_id=bid,
                    attempt=attempts_now,
                    max_attempts=max_attempts,
                    in_dungeon=in_dungeon,
                    phase=out.get("phase"),
                )
                out["status"] = "active_battle_pending"
            return out

        return res

    def _active_aborted_encounter_keys(self, now: Optional[int] = None) -> set[str]:
        """Return active (non-expired) per-char aborted encounter blacklist keys (`id:...`, `sig:...`)."""
        now_ts = int(time.time()) if now is None else int(now)
        raw = self.state.data.get("aborted_encounters_until")
        if not isinstance(raw, dict) or not raw:
            return set()
        active: dict[str, int] = {}
        changed = False
        for k, v in raw.items():
            try:
                until = int(v)
            except (TypeError, ValueError):
                changed = True
                continue
            if until > now_ts:
                active[str(k)] = until
            else:
                changed = True
        if changed:
            self.state.data["aborted_encounters_until"] = active
        return set(active.keys())

    def _active_lost_encounter_keys(self, now: Optional[int] = None) -> set[str]:
        """Return active (non-expired) overland encounter blacklist keys (defeats + aborted battles)."""
        now_ts = int(time.time()) if now is None else int(now)
        keys: set[str] = set()
        raw = self.state.data.get("lost_encounters_until")
        if isinstance(raw, dict) and raw:
            active: dict[str, int] = {}
            changed = False
            for k, v in raw.items():
                try:
                    until = int(v)
                except (TypeError, ValueError):
                    changed = True
                    continue
                if until > now_ts:
                    active[str(k)] = until
                else:
                    changed = True
            if changed:
                self.state.data["lost_encounters_until"] = active
            keys.update(active.keys())
        keys.update(self._active_aborted_encounter_keys(now=now_ts))
        return keys

    def _earliest_blacklist_expiry_for_map(self, map_id: str, now_ts: int) -> Optional[int]:
        if not map_id:
            return None
        ml = str(map_id).lower()
        earliest: Optional[int] = None
        for field_name in ("lost_encounters_until", "aborted_encounters_until"):
            raw = self.state.data.get(field_name)
            if not isinstance(raw, dict):
                continue
            for k, v in raw.items():
                try:
                    until = int(v)
                except (TypeError, ValueError):
                    continue
                if until <= now_ts:
                    continue
                kl = str(k).lower()
                if f"sig:{ml}|" in kl or f"fam:{ml}|" in kl or kl.startswith(f"{ml}|") or f"-{ml}" in kl:
                    if earliest is None or until < earliest:
                        earliest = until
        return earliest

    def _quest_has_active_blacklist(self, quest_id: str, blacklisted_keys: set[str]) -> bool:
        if not blacklisted_keys:
            return False
        qdef = self.catalog.quests.get(str(quest_id)) or {}
        maps: set[str] = set()
        for obj in qdef.get("objectives") or []:
            if obj.get("kind") == "kill":
                for m in obj.get("maps") or []:
                    maps.add(str(m))
                tgt = str(obj.get("target") or "")
                if tgt:
                    maps.update(self.catalog.maps_spawning_monster(tgt))
        if not maps:
            return bool(blacklisted_keys)
        for k in blacklisted_keys:
            kl = str(k).lower()
            for m in maps:
                ml = m.lower()
                if f"sig:{ml}|" in kl or f"fam:{ml}|" in kl or kl.startswith(f"{ml}|") or f"-{ml}" in kl:
                    return True
        return False

    def _active_blocked_quests(
        self,
        now: Optional[int] = None,
        *,
        blacklisted_keys: Optional[set[str]] = None,
    ) -> dict[str, int]:
        """Return non-expired per-char blocked quests; auto-recovers immediately when blacklist expires."""
        now_ts = int(time.time()) if now is None else int(now)
        raw_until = self.state.data.get("quest_blocked_until")
        raw_reason = self.state.data.get("quest_blocked_reason")
        reasons = dict(raw_reason) if isinstance(raw_reason, dict) else {}
        if not isinstance(raw_until, dict) or not raw_until:
            return {}
        active: dict[str, int] = {}
        active_reasons: dict[str, str] = {}
        changed = False
        for qid, v in raw_until.items():
            qkey = str(qid)
            try:
                until = int(v)
            except (TypeError, ValueError):
                changed = True
                continue
            if until <= now_ts:
                changed = True
                continue
            reason = str(reasons.get(qkey) or "")
            if (
                blacklisted_keys is not None
                and reason.startswith("blacklisted")
                and not self._quest_has_active_blacklist(qkey, blacklisted_keys)
            ):
                changed = True
                continue
            active[qkey] = until
            if reason:
                active_reasons[qkey] = reason
        if changed:
            self.state.update(quest_blocked_until=active, quest_blocked_reason=active_reasons)
            self._save_active_char_state()
        return active

    def _mark_quest_blocked(
        self,
        char_id: str,
        quest_id: str,
        map_id: str,
        monster_id: str,
        reason: str,
        blacklisted_keys: Optional[set[str]] = None,
        now: Optional[int] = None,
        cooldown_s: Optional[int] = None,
    ) -> int:
        """Temporarily defer a quest whose kill target has no safe encounter or whose NPC is unreachable (never abandons quest)."""
        now_ts = int(time.time()) if now is None else int(now)
        if cooldown_s is not None:
            base_cd = max(30, int(cooldown_s))
        elif str(reason or "").startswith("npc_unreachable"):
            base_cd = max(30, int(getattr(self.config.combat, "npc_unreachable_cooldown_s", 300)))
        else:
            base_cd = max(60, int(getattr(self.config.combat, "quest_blocked_cooldown_s", 300)))
        expire_ts = now_ts + base_cd
        if not str(reason or "").startswith("npc_unreachable"):
            earliest_bl = self._earliest_blacklist_expiry_for_map(map_id, now_ts)
            if earliest_bl is not None and earliest_bl < expire_ts:
                expire_ts = max(now_ts + 1, earliest_bl)

        raw_until = self.state.data.get("quest_blocked_until")
        raw_reason = self.state.data.get("quest_blocked_reason")
        blocked = {
            str(k): int(v)
            for k, v in (raw_until.items() if isinstance(raw_until, dict) else [])
            if isinstance(v, (int, float)) and int(v) > now_ts
        }
        reasons = {
            str(k): str(v)
            for k, v in (raw_reason.items() if isinstance(raw_reason, dict) else [])
            if str(k) in blocked
        }
        prev_until = blocked.get(quest_id, 0)
        prev_reason = reasons.get(quest_id, "")
        blocked[quest_id] = expire_ts
        reasons[quest_id] = str(reason or "no_safe_encounter_available")
        self.state.update(quest_blocked_until=blocked, quest_blocked_reason=reasons)
        self._save_active_char_state()

        # Log when newly blocked, reason changed, or throttle window elapsed
        log_interval = max(30, int(getattr(self.config.combat, "no_safe_action_log_interval_s", 300)))
        now_mono = time.monotonic()
        last_logged = float(self._last_quest_block_log_at.get(quest_id, 0.0))
        if prev_until <= now_ts or prev_reason != reasons[quest_id] or (now_mono - last_logged) >= log_interval:
            self._last_quest_block_log_at[quest_id] = now_mono
            self.logger.emit(
                "quest_blocked_no_safe_encounter",
                level="INFO",
                char_id=char_id,
                quest_id=quest_id,
                map_id=map_id,
                monster_id=monster_id or None,
                reason=reasons[quest_id],
                until=expire_ts,
            )
        return expire_ts

    def _clear_quest_blocked(self, quest_id: str) -> None:
        raw_until = self.state.data.get("quest_blocked_until")
        raw_reason = self.state.data.get("quest_blocked_reason")
        if not isinstance(raw_until, dict) or quest_id not in raw_until:
            return
        blocked = dict(raw_until)
        blocked.pop(quest_id, None)
        reasons = dict(raw_reason) if isinstance(raw_reason, dict) else {}
        reasons.pop(quest_id, None)
        self._last_quest_block_log_at.pop(quest_id, None)
        self.state.update(quest_blocked_until=blocked, quest_blocked_reason=reasons)
        self._save_active_char_state()

    def _active_blocked_hunt_targets(
        self,
        now: Optional[int] = None,
        *,
        blacklisted_keys: Optional[set[str]] = None,
    ) -> set[tuple[str, str]]:
        now_ts = int(time.time()) if now is None else int(now)
        raw = self.state.data.get("blocked_hunt_targets_until")
        if not isinstance(raw, dict) or not raw:
            return set()
        active: dict[str, int] = {}
        out: set[tuple[str, str]] = set()
        changed = False
        for k, v in raw.items():
            try:
                until = int(v)
            except (TypeError, ValueError):
                changed = True
                continue
            if until <= now_ts or "|" not in str(k):
                changed = True
                continue
            mid, mon = str(k).split("|", 1)
            active[str(k)] = until
            out.add((mid, mon))
        if changed:
            self.state.update(blocked_hunt_targets_until=active)
            self._save_active_char_state()
        return out

    def _mark_hunt_target_blocked(
        self,
        map_id: str,
        monster_id: str,
        blacklisted_keys: Optional[set[str]] = None,
        now: Optional[int] = None,
    ) -> int:
        if not map_id or not monster_id:
            return 0
        now_ts = int(time.time()) if now is None else int(now)
        base_cd = max(60, int(getattr(self.config.combat, "quest_blocked_cooldown_s", 300)))
        expire_ts = now_ts + base_cd
        earliest_bl = self._earliest_blacklist_expiry_for_map(map_id, now_ts)
        if earliest_bl is not None and earliest_bl < expire_ts:
            expire_ts = max(now_ts + 1, earliest_bl)
        raw = self.state.data.get("blocked_hunt_targets_until")
        active = {
            str(k): int(v)
            for k, v in (raw.items() if isinstance(raw, dict) else [])
            if isinstance(v, (int, float)) and int(v) > now_ts
        }
        active[f"{map_id}|{monster_id}"] = expire_ts
        self.state.update(blocked_hunt_targets_until=active)
        self._save_active_char_state()
        return expire_ts

    def _emit_idle_no_safe_action_throttled(
        self,
        char_id: str,
        cur_map: str,
        reason: str,
        blocked_quests: set[str],
        blacklisted_keys: set[str],
        *,
        blocked_hunt_targets: Optional[set[tuple[str, str]]] = None,
        blocked_gather_maps: Optional[set[str]] = None,
        node_cooldown_count: int = 0,
    ) -> bool:
        """Emit `idle_no_safe_action` once per state change or throttle interval; return True if throttled."""
        interval = max(30, int(getattr(self.config.combat, "no_safe_action_log_interval_s", 300)))
        hunt_list = sorted(f"{m}|{mon}" for m, mon in (blocked_hunt_targets or set()))
        gmap_list = sorted(blocked_gather_maps or set())
        sig = (
            char_id,
            cur_map,
            reason,
            tuple(sorted(blocked_quests)),
            tuple(sorted(blacklisted_keys)),
            tuple(hunt_list),
            tuple(gmap_list),
        )
        now_mono = time.monotonic()
        if sig == self._last_idle_log_sig and (now_mono - self._last_idle_log_at) < interval:
            return True
        self._last_idle_log_sig = sig
        self._last_idle_log_at = now_mono
        self.logger.emit(
            "idle_no_safe_action",
            level="INFO",
            char_id=char_id,
            map_id=cur_map,
            reason=reason,
            blocked_quests=sorted(blocked_quests),
            active_blacklists=len(blacklisted_keys),
            blocked_hunt_targets=hunt_list,
            blocked_gather_maps=gmap_list,
            node_cooldowns=int(node_cooldown_count),
            fallback_tried=["active_quests", "available_quests", "safe_hunt", "fallback_gather"],
        )
        return False

    @staticmethod
    def _extract_battle_enemy_types(battle: Optional[dict[str, Any]]) -> list[str]:
        if not isinstance(battle, dict):
            return []
        direct = [str(e) for e in (battle.get("enemyEncounterTypes") or []) if e]
        if direct:
            return direct
        units = battle.get("units") or {}
        if isinstance(units, dict):
            from_units = [
                str(
                    u.get("encounterType")
                    or u.get("monsterId")
                    or u.get("monsterType")
                    or u.get("type")
                    or ""
                )
                for u in units.values()
                if isinstance(u, dict) and u.get("team") != "player"
            ]
            from_units = [e for e in from_units if e]
            if from_units:
                return from_units
        enc_type = str(battle.get("encounterType") or "").strip()
        if enc_type:
            cnt = max(1, int(battle.get("groupSize") or 1))
            return [enc_type] * cnt
        return []

    def _record_overland_encounter_loss(
        self,
        char_id: str,
        map_id: str,
        group: Optional[dict[str, Any]],
        battle: Optional[dict[str, Any]] = None,
        *,
        now: Optional[int] = None,
    ) -> None:
        """Persist overland encounter id, group signature, and monster-family cooldown after defeat (never touches dungeons)."""
        cur_map = str(
            map_id
            or (group or {}).get("mapId")
            or (battle or {}).get("originMapId")
            or (battle or {}).get("mapId")
            or self.state.data.get("last_battle_map_id")
            or ""
        )
        if cur_map and self._find_dungeon_by_map(cur_map)[0]:
            return
        now_ts = int(time.time()) if now is None else int(now)
        cooldown_s = max(60, int(getattr(self.config.combat, "lost_encounter_cooldown_s", 10800)))
        expire_ts = now_ts + cooldown_s

        enc_id = str((group or {}).get("id") or (battle or {}).get("encounterId") or "").strip()
        if not enc_id:
            stored_map = str(self.state.data.get("last_battle_map_id") or "")
            if not cur_map or not stored_map or stored_map == cur_map:
                enc_id = str(self.state.data.get("last_battle_encounter_id") or "").strip()
        sig = ""
        group_size = 0
        if isinstance(group, dict):
            sig = encounter_group_signature(group, map_id=cur_map)
            enemies = [e for e in (group.get("enemyEncounterTypes") or []) if e]
            group_size = len(enemies) or int(group.get("size") or 0)
        elif isinstance(battle, dict):
            enemy_types = self._extract_battle_enemy_types(battle)
            if enemy_types:
                group_size = len(enemy_types)
                sig = encounter_group_signature(
                    {"mapId": cur_map, "enemyEncounterTypes": enemy_types},
                    map_id=cur_map,
                )

        # Prune expired entries before writing
        raw = self.state.data.get("lost_encounters_until")
        lost: dict[str, int] = {}
        if isinstance(raw, dict):
            for k, v in raw.items():
                try:
                    if int(v) > now_ts:
                        lost[str(k)] = int(v)
                except (TypeError, ValueError):
                    continue
        if enc_id:
            lost[f"id:{enc_id}"] = expire_ts
        if sig:
            lost[f"sig:{sig}"] = expire_ts
        # V4.1: Also blacklist roaming monster family on this map for 3h so losing to
        # `roaming-<monster>-<map>-<n>` blocks other slots/groups of that monster family on the same map.
        fam_key: Optional[str] = None
        if cur_map and bool(getattr(self.config.combat, "blacklist_roaming_family_on_loss", True)):
            lead_mon = extract_roaming_monster_id(enc_id)
            if not lead_mon and isinstance(group, dict):
                lead_mon = str(group.get("encounterType") or "")
                if not lead_mon:
                    g_en = [str(e) for e in (group.get("enemyEncounterTypes") or []) if e]
                    if g_en:
                        lead_mon = g_en[0]
            if not lead_mon and isinstance(battle, dict):
                b_en = self._extract_battle_enemy_types(battle)
                if b_en:
                    lead_mon = str(b_en[0])
            fam = monster_family(lead_mon)
            if fam:
                fam_key = f"fam:{cur_map}|{fam}"
                lost[fam_key] = expire_ts
        if not enc_id and not sig and not fam_key:
            return

        self.state.update(
            lost_encounters_until=lost,
            last_loss_at=now_ts,
            last_loss_encounter_id=enc_id or self.state.data.get("last_loss_encounter_id"),
        )
        self._save_active_char_state()
        self.logger.emit(
            "encounter_lost_blacklisted",
            level="WARN",
            char_id=char_id,
            map_id=cur_map,
            encounter_id=enc_id or None,
            signature=sig or None,
            monster_family=fam_key,
            group_size=group_size,
            cooldown_s=cooldown_s,
            until=expire_ts,
        )

    def _record_overland_encounter_abort(
        self,
        char_id: str,
        map_id: str,
        group: Optional[dict[str, Any]],
        *,
        battle: Optional[dict[str, Any]] = None,
        reason: str = "turn_limit",
        now: Optional[int] = None,
    ) -> None:
        """Persist per-char aborted overland encounter id & group signature cooldown (never touches dungeons)."""
        cur_map = str(
            map_id
            or (group or {}).get("mapId")
            or (battle or {}).get("originMapId")
            or (battle or {}).get("mapId")
            or self.state.data.get("last_battle_map_id")
            or ""
        )
        if cur_map and self._find_dungeon_by_map(cur_map)[0]:
            return
        now_ts = int(time.time()) if now is None else int(now)
        cooldown_s = max(60, int(getattr(self.config.combat, "aborted_encounter_cooldown_s", 10800)))
        expire_ts = now_ts + cooldown_s

        enc_id = str((group or {}).get("id") or (battle or {}).get("encounterId") or "").strip()
        if not enc_id:
            stored_map = str(self.state.data.get("last_battle_map_id") or "")
            if not cur_map or not stored_map or stored_map == cur_map:
                enc_id = str(self.state.data.get("last_battle_encounter_id") or "").strip()
        sig = ""
        group_size = 0
        if isinstance(group, dict):
            sig = encounter_group_signature(group, map_id=cur_map)
            enemies = [e for e in (group.get("enemyEncounterTypes") or []) if e]
            group_size = len(enemies) or int(group.get("size") or 0)
        elif isinstance(battle, dict):
            enemy_types = self._extract_battle_enemy_types(battle)
            if enemy_types:
                group_size = len(enemy_types)
                sig = encounter_group_signature(
                    {"mapId": cur_map, "enemyEncounterTypes": enemy_types},
                    map_id=cur_map,
                )

        raw = self.state.data.get("aborted_encounters_until")
        aborted: dict[str, int] = {}
        if isinstance(raw, dict):
            for k, v in raw.items():
                try:
                    if int(v) > now_ts:
                        aborted[str(k)] = int(v)
                except (TypeError, ValueError):
                    continue
        if enc_id:
            aborted[f"id:{enc_id}"] = expire_ts
        if sig:
            aborted[f"sig:{sig}"] = expire_ts
        if not enc_id and not sig:
            return

        self.state.update(aborted_encounters_until=aborted)
        self._save_active_char_state()
        self.logger.emit(
            "encounter_aborted_blacklisted",
            level="WARN",
            char_id=char_id,
            map_id=cur_map,
            encounter_id=enc_id or None,
            signature=sig or None,
            group_size=group_size,
            reason=reason,
            cooldown_s=cooldown_s,
            until=expire_ts,
        )

    def _clear_aborted_encounter_on_win(
        self,
        char_id: str,
        map_id: str,
        group: Optional[dict[str, Any]],
        *,
        battle: Optional[dict[str, Any]] = None,
    ) -> None:
        """Clear matching aborted-encounter keys when winning normally (preserves loss blacklist)."""
        raw = self.state.data.get("aborted_encounters_until")
        if not isinstance(raw, dict) or not raw:
            return
        cur_map = str(
            map_id
            or (group or {}).get("mapId")
            or (battle or {}).get("originMapId")
            or (battle or {}).get("mapId")
            or ""
        )
        drop_keys: set[str] = set()
        enc_id = str((group or {}).get("id") or (battle or {}).get("encounterId") or "").strip()
        if enc_id:
            drop_keys.add(f"id:{enc_id}")
        if isinstance(group, dict):
            sig = encounter_group_signature(group, map_id=cur_map)
            if sig:
                drop_keys.add(f"sig:{sig}")
        elif isinstance(battle, dict):
            enemy_types = self._extract_battle_enemy_types(battle)
            if enemy_types:
                sig = encounter_group_signature(
                    {"mapId": cur_map, "enemyEncounterTypes": enemy_types},
                    map_id=cur_map,
                )
                if sig:
                    drop_keys.add(f"sig:{sig}")
        if not drop_keys:
            return
        updated = {k: v for k, v in raw.items() if k not in drop_keys}
        if len(updated) != len(raw):
            self.state.update(aborted_encounters_until=updated)
            self._save_active_char_state()

    def _run_battle_to_completion(
        self,
        char_id: str,
        primary_element: str,
        attrs: dict[str, int],
        initial_battle: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Step through active combat using tactical Farstrider + LOS + Challenge solver."""
        battle = initial_battle or self.client.get_battle(char_id)
        turns = 0
        turn_limit = max(10, int(getattr(self.config.combat, "battle_turn_limit", 120)))
        stall_rounds_limit = max(3, int(getattr(self.config.combat, "battle_stall_rounds", 12)))
        enemy_wait_polls = 0
        placement_polls = 0
        ready_sent = False
        rejected_keys: set[str] = set()
        last_round_turn_sig: tuple[Any, ...] = ()
        last_wait_sig: tuple[Any, ...] = ()
        consecutive_cmd_errors = 0
        ownership_refresh_used = False
        ownership_403_count = 0
        aborted_reason: Optional[str] = None
        surrendered = False
        min_enemy_alive: Optional[int] = None
        min_enemy_ehp: Optional[int] = None
        stalled_rounds = 0
        stalled_cmds = 0
        last_active_round: Any = None

        def _enemy_progress_snapshot(b: Optional[dict[str, Any]]) -> tuple[int, int]:
            if not isinstance(b, dict):
                return (0, 0)
            us = b.get("units") or {}
            if not isinstance(us, dict):
                return (0, 0)
            alive_cnt = 0
            total_ehp = 0
            for u in us.values():
                if isinstance(u, dict) and u.get("team") != "player" and u.get("alive", True):
                    alive_cnt += 1
                    total_ehp += max(0, int(u.get("hp", 0))) + max(0, int(u.get("shield", 0)))
            return (alive_cnt, total_ehp)

        def _attempt_surrender(
            cur_battle: Optional[dict[str, Any]], reason_tag: str
        ) -> tuple[Optional[dict[str, Any]], bool, str]:
            """Bounded turn-aware surrender with refresh + backoff on NOT_YOUR_TURN / HTTP 422."""
            if not isinstance(cur_battle, dict) or self._is_battle_completed(cur_battle):
                return cur_battle, False, "already_completed"

            max_retries = max(1, int(getattr(self.config.combat, "battle_surrender_max_retries", 4)))
            max_wait_polls = max(1, int(getattr(self.config.combat, "battle_surrender_wait_polls", 20)))

            def _is_own_turn_now(b: dict[str, Any]) -> tuple[bool, Optional[str]]:
                own_u = resolve_own_player_unit(b, char_id=char_id)
                if own_u is None:
                    return False, None
                uid_now = str(own_u.get("id") or f"player:{char_id}")
                auid_now = b.get("activeUnitId")
                ph_now = b.get("phase")
                my_t = (
                    (not auid_now)
                    or (auid_now == uid_now)
                    or (auid_now == "player" and uid_now == f"player:{char_id}")
                )
                if ph_now == "ACTIVE" and ((not my_t) or (not own_u.get("alive", True))):
                    return False, uid_now
                return True, uid_now

            b_now: Optional[dict[str, Any]] = cur_battle
            for attempt in range(1, max_retries + 1):
                if not isinstance(b_now, dict) or self._is_battle_completed(b_now):
                    return b_now, False, "completed_while_waiting"

                my_turn_now, uid = _is_own_turn_now(b_now)
                if uid is None:
                    return b_now, False, "no_own_unit"

                # Wait (bounded) until it is actually our turn before sending battle.surrender
                if not my_turn_now:
                    for wp in range(1, max_wait_polls + 1):
                        time.sleep(min(0.6, 0.15 + 0.05 * wp))
                        try:
                            b_now = self.client.get_battle(char_id)
                        except ApiHttpError as gexc:
                            if gexc.status == 404:
                                return {"phase": "COMPLETED", "winner": None}, False, "completed_while_waiting"
                            break
                        except Exception:
                            break
                        if not isinstance(b_now, dict) or self._is_battle_completed(b_now):
                            return b_now, False, "completed_while_waiting"
                        my_turn_now, uid = _is_own_turn_now(b_now)
                        if my_turn_now or uid is None:
                            break

                if uid is None:
                    return b_now, False, "no_own_unit"
                if not my_turn_now:
                    self.logger.emit(
                        "battle_surrender_deferred",
                        level="INFO" if attempt < max_retries else "WARN",
                        char_id=char_id,
                        reason=reason_tag,
                        attempt=attempt,
                        max_retries=max_retries,
                        phase=(b_now or {}).get("phase"),
                        active_unit_id=(b_now or {}).get("activeUnitId"),
                    )
                    if attempt < max_retries:
                        time.sleep(min(1.0, 0.25 * attempt))
                        continue
                    return b_now, False, "not_your_turn_active"

                try:
                    res_b = self.client.battle_command(char_id, {"type": "battle.surrender", "unitId": uid})
                    ok = self._is_battle_completed(res_b)
                    if not ok:
                        try:
                            refreshed_b = self.client.get_battle(char_id)
                            if self._is_battle_completed(refreshed_b):
                                res_b = refreshed_b
                                ok = True
                        except ApiHttpError as gexc:
                            if gexc.status == 404:
                                res_b = {"phase": "COMPLETED", "winner": None}
                                ok = True
                        except Exception:
                            pass
                    if ok:
                        self.logger.emit(
                            "battle_surrendered",
                            level="WARN",
                            char_id=char_id,
                            reason=reason_tag,
                            surrendered=True,
                            phase=(res_b or {}).get("phase"),
                            turns=turns,
                            attempts=attempt,
                        )
                        return (res_b if isinstance(res_b, dict) else b_now), True, "surrendered"
                    b_now = res_b if isinstance(res_b, dict) else b_now
                    if attempt < max_retries:
                        time.sleep(min(1.0, 0.25 * attempt))
                        continue
                    self.logger.emit(
                        "battle_surrender_failed",
                        level="WARN",
                        char_id=char_id,
                        reason=reason_tag,
                        attempts=attempt,
                        still_active=True,
                        error="surrender returned non-completed state",
                    )
                    return b_now, False, "surrender_not_completed"
                except Exception as sexc:
                    if self._is_surrender_422_error(sexc):
                        try:
                            refreshed_b = self.client.get_battle(char_id)
                            if isinstance(refreshed_b, dict):
                                b_now = refreshed_b
                            if self._is_battle_completed(b_now):
                                return b_now, False, "completed_after_422"
                        except ApiHttpError as gexc:
                            if gexc.status == 404:
                                return {"phase": "COMPLETED", "winner": None}, False, "completed_after_422"
                        except Exception:
                            pass
                        if attempt < max_retries:
                            self.logger.emit(
                                "battle_surrender_retry",
                                level="INFO",
                                char_id=char_id,
                                reason=reason_tag,
                                attempt=attempt,
                                max_retries=max_retries,
                                phase=(b_now or {}).get("phase"),
                                active_unit_id=(b_now or {}).get("activeUnitId"),
                                error=str(sexc)[:200],
                            )
                            time.sleep(min(1.2, 0.25 * attempt))
                            continue
                        self.logger.emit(
                            "battle_surrender_failed",
                            level="WARN",
                            char_id=char_id,
                            reason=reason_tag,
                            attempts=attempt,
                            still_active=True,
                            error=str(sexc)[:240],
                        )
                        return b_now, False, "surrender_422_still_active"
                    self.logger.emit(
                        "battle_surrender_failed",
                        level="WARN",
                        char_id=char_id,
                        reason=reason_tag,
                        error=str(sexc)[:240],
                    )
                    return b_now, False, "surrender_error"

            return b_now, False, "surrender_422_still_active"

        surrender_status = ""

        while battle and battle.get("phase") != "COMPLETED" and turns < turn_limit:
            phase = battle.get("phase")
            active_uid = battle.get("activeUnitId")
            units = battle.get("units") or {}
            player = resolve_own_player_unit(battle, char_id=char_id)

            # Track enemy HP/alive progress for stall detection once battle is ACTIVE
            if phase == "ACTIVE":
                cur_alive, cur_ehp = _enemy_progress_snapshot(battle)
                if cur_alive > 0:
                    if min_enemy_alive is None:
                        min_enemy_alive = cur_alive
                        min_enemy_ehp = cur_ehp
                    elif cur_alive < min_enemy_alive or (min_enemy_ehp is not None and cur_ehp < min_enemy_ehp):
                        min_enemy_alive = min(min_enemy_alive, cur_alive)
                        min_enemy_ehp = min(min_enemy_ehp, cur_ehp) if min_enemy_ehp is not None else cur_ehp
                        stalled_rounds = 0
                        stalled_cmds = 0

            # Guard: battle snapshot has units, but none belong to our char_id
            if isinstance(units, dict) and units and player is None:
                if not ownership_refresh_used:
                    ownership_refresh_used = True
                    try:
                        battle = self.client.get_battle(char_id)
                    except ApiHttpError as gexc:
                        if gexc.status == 404:
                            battle = {"phase": "COMPLETED", "winner": None}
                            break
                        aborted_reason = "ownership_refresh_failed"
                        break
                    except Exception:
                        aborted_reason = "ownership_refresh_failed"
                        break
                    if not battle or battle.get("phase") == "COMPLETED":
                        break
                    units = battle.get("units") or {}
                    player = resolve_own_player_unit(battle, char_id=char_id)
                if isinstance(units, dict) and units and player is None:
                    self.logger.emit(
                        "battle_ownership_mismatch",
                        level="WARN",
                        char_id=char_id,
                        battle_id=battle.get("battleId") or battle.get("id"),
                        phase=phase,
                        active_unit_id=active_uid,
                        unit_ids=list(units.keys())[:8],
                    )
                    self._mark_stale_battle(char_id, battle)
                    aborted_reason = "ownership_mismatch"
                    break

            player_id = str((player or {}).get("id") or f"player:{char_id}")

            # Reset rejected keys whenever turn/round/position/AP/MP/casts change
            casts_map = (player or {}).get("castsThisTurn") or {}
            sig = (
                phase,
                battle.get("round"),
                active_uid,
                (player or {}).get("ap"),
                (player or {}).get("mp"),
                tuple(sorted(((player or {}).get("position") or {}).items())),
                tuple(sorted(casts_map.items())),
            )
            if sig != last_round_turn_sig:
                rejected_keys.clear()
                last_round_turn_sig = sig

            # In co-op PLACEMENT, avoid spamming battle.ready once already ready
            if phase == "PLACEMENT" and (ready_sent or (player and player.get("ready"))):
                placement_polls += 1
                if placement_polls > 40:
                    self.logger.emit("battle_placement_wait_timeout", level="WARN", char_id=char_id)
                    aborted_reason = "placement_timeout"
                    break
                time.sleep(0.5 + random.uniform(0.0, 0.35))
                try:
                    battle = self.client.get_battle(char_id)
                except ApiHttpError as gexc:
                    if gexc.status == 404:
                        battle = {"phase": "COMPLETED", "winner": None}
                    else:
                        aborted_reason = "placement_refresh_failed"
                    break
                except Exception:
                    aborted_reason = "placement_refresh_failed"
                    break
                if placement_polls % 8 == 0 and not (player and player.get("ready")):
                    ready_sent = False
                continue

            placement_polls = 0
            is_my_turn = (
                (not active_uid)
                or (active_uid == player_id)
                or (active_uid == "player" and player_id == f"player:{char_id}")
            )
            if phase == "ACTIVE" and ((not is_my_turn) or (player and not player.get("alive", True))):
                # Enemy or ally player turn resolving (or player defeated awaiting completion) -> wait and re-fetch
                wait_sig = (phase, battle.get("round"), active_uid)
                if wait_sig != last_wait_sig:
                    enemy_wait_polls = 0
                    last_wait_sig = wait_sig
                enemy_wait_polls += 1
                if enemy_wait_polls > 90:
                    self.logger.emit(
                        "battle_enemy_wait_timeout",
                        level="WARN",
                        char_id=char_id,
                        round=battle.get("round"),
                        active_unit_id=active_uid,
                    )
                    aborted_reason = "wait_timeout"
                    break
                time.sleep(0.35 + random.uniform(0.0, 0.45))
                try:
                    battle = self.client.get_battle(char_id)
                except ApiHttpError as gexc:
                    if gexc.status == 404:
                        battle = {"phase": "COMPLETED", "winner": None}
                    else:
                        aborted_reason = "wait_refresh_failed"
                    break
                except Exception:
                    aborted_reason = "wait_refresh_failed"
                    break
                continue

            enemy_wait_polls = 0
            prev_round = battle.get("round")
            turns += 1
            cmd = self.strategy.choose_battle_action(
                battle,
                primary_element,
                attrs,
                rejected_keys=rejected_keys,
                priority_monster_ids=self._battle_priority_monsters or None,
                char_id=char_id,
            )
            if cmd.get("type") == "battle.noop":
                self.logger.emit(
                    "battle_ownership_mismatch",
                    level="WARN",
                    char_id=char_id,
                    battle_id=battle.get("battleId") or battle.get("id"),
                    phase=phase,
                    active_unit_id=active_uid,
                    reason=cmd.get("reason"),
                )
                self._mark_stale_battle(char_id, battle)
                aborted_reason = "ownership_mismatch"
                break

            self.scheduler.sleep_human(multiplier=0.55)
            try:
                battle = self.client.battle_command(char_id, cmd)
                consecutive_cmd_errors = 0
                if cmd.get("type") == "battle.ready":
                    ready_sent = True
                self.logger.emit(
                    "battle_cmd",
                    char_id=char_id,
                    cmd_type=cmd.get("type"),
                    phase=battle.get("phase"),
                    round=battle.get("round"),
                    spell_id=cmd.get("spellId"),
                    target_id=cmd.get("targetUnitId"),
                )
                if battle and battle.get("phase") == "ACTIVE" and phase == "ACTIVE":
                    after_alive, after_ehp = _enemy_progress_snapshot(battle)
                    if after_alive > 0:
                        if min_enemy_alive is None:
                            min_enemy_alive = after_alive
                            min_enemy_ehp = after_ehp
                        elif after_alive < min_enemy_alive or (min_enemy_ehp is not None and after_ehp < min_enemy_ehp):
                            min_enemy_alive = min(min_enemy_alive, after_alive)
                            min_enemy_ehp = min(min_enemy_ehp, after_ehp) if min_enemy_ehp is not None else after_ehp
                            stalled_rounds = 0
                            stalled_cmds = 0
                        else:
                            stalled_cmds += 1
                            cur_round = battle.get("round")
                            if cmd.get("type") == "battle.end_turn" or (
                                cur_round is not None and prev_round is not None and cur_round != prev_round
                            ):
                                stalled_rounds += 1
                            elif cur_round is not None and last_active_round is not None and cur_round != last_active_round:
                                stalled_rounds += 1
                            last_active_round = cur_round
                        if stalled_rounds >= stall_rounds_limit or stalled_cmds >= stall_rounds_limit * 2:
                            aborted_reason = "stalled"
                            self.logger.emit(
                                "battle_stall_guard_triggered",
                                level="WARN",
                                char_id=char_id,
                                reason="stalled",
                                battle_id=battle.get("battleId") or battle.get("id"),
                                arena_id=battle.get("arenaId"),
                                round=battle.get("round"),
                                turns=turns,
                                stalled_rounds=stalled_rounds,
                                enemy_ehp=after_ehp,
                            )
                            battle, surrendered, surrender_status = _attempt_surrender(battle, "stalled")
                            break
            except (ApiHttpError, ColyseusCommandError, RuntimeError) as exc:
                is_ownership_err = self._is_battle_ownership_error(exc)
                consecutive_cmd_errors += 1
                rejected_keys.add(self._cmd_key(cmd))
                self.logger.emit(
                    "battle_cmd_rejected",
                    level="WARN",
                    char_id=char_id,
                    cmd=cmd,
                    ownership_error=is_ownership_err,
                    error=str(exc),
                )
                # Refresh authoritative battle state
                try:
                    battle = self.client.get_battle(char_id)
                except ApiHttpError as gexc:
                    if gexc.status == 404:
                        battle = {"phase": "COMPLETED", "winner": None}
                    else:
                        aborted_reason = "ownership_mismatch" if is_ownership_err else "refresh_failed"
                    break
                except Exception:
                    aborted_reason = "ownership_mismatch" if is_ownership_err else "refresh_failed"
                    break
                if battle and battle.get("phase") == "COMPLETED":
                    break
                if is_ownership_err:
                    ownership_403_count += 1
                    refreshed_player = resolve_own_player_unit(battle, char_id=char_id)
                    if ownership_403_count >= 2 or refreshed_player is None:
                        self.logger.emit(
                            "battle_ownership_aborted",
                            level="WARN",
                            char_id=char_id,
                            battle_id=(battle or {}).get("battleId") or (battle or {}).get("id"),
                            attempts=ownership_403_count,
                        )
                        self._mark_stale_battle(char_id, battle)
                        aborted_reason = "ownership_mismatch"
                        break
                    continue
                if consecutive_cmd_errors >= 5:
                    # Force end turn to prevent infinite loop (only with verified own unit)
                    own_now = resolve_own_player_unit(battle or {}, char_id=char_id)
                    if own_now is None:
                        aborted_reason = "cmd_errors_no_own_unit"
                        break
                    own_uid = str(own_now.get("id") or f"player:{char_id}")
                    try:
                        battle = self.client.battle_command(
                            char_id, {"type": "battle.end_turn", "unitId": own_uid}
                        )
                        consecutive_cmd_errors = 0
                    except Exception:
                        aborted_reason = "cmd_errors_exhausted"
                        break

        # Pre-turn-limit guard: attempt safe surrender before aborting
        if (
            aborted_reason is None
            and battle
            and battle.get("phase") != "COMPLETED"
            and battle.get("winner") is None
            and turns >= turn_limit
        ):
            aborted_reason = "turn_limit"
            self.logger.emit(
                "battle_stall_guard_triggered",
                level="WARN",
                char_id=char_id,
                reason="turn_limit",
                battle_id=battle.get("battleId") or battle.get("id"),
                arena_id=battle.get("arenaId"),
                round=battle.get("round"),
                turns=turns,
                stalled_rounds=stalled_rounds,
            )
            battle, surrendered, surrender_status = _attempt_surrender(battle, "turn_limit")

        completed = self._is_battle_completed(battle)
        # If battle finished with a player win while waiting to surrender, credit the real victory!
        if (
            aborted_reason is not None
            and completed
            and not surrendered
            and str((battle or {}).get("winner") or "").lower() == "player"
        ):
            aborted_reason = None

        # V2.7: If surrender was rejected with NOT_YOUR_TURN / HTTP 422 and server battle is STILL ACTIVE,
        # do NOT emit battle_aborted and do NOT record in aborted_battles_until; defer cleanly for reconciliation!
        if (
            not completed
            and surrender_status in ("not_your_turn_active", "surrender_422_still_active", "surrender_not_completed")
        ):
            self.logger.emit(
                "battle_still_active_deferred",
                level="INFO",
                char_id=char_id,
                reason=aborted_reason or "turn_limit",
                surrender_status=surrender_status,
                phase=(battle or {}).get("phase"),
                round=(battle or {}).get("round"),
                turns=turns,
                stalled_rounds=stalled_rounds,
                battle_id=(battle or {}).get("battleId") or (battle or {}).get("id"),
            )
            out = dict(battle or {})
            out["status"] = "active_battle_pending"
            out["aborted"] = False
            out["server_active"] = True
            out["server_completed"] = False
            out["surrendered"] = False
            out["stall_reason"] = aborted_reason or "turn_limit"
            out["surrender_status"] = surrender_status
            return out

        if aborted_reason is not None or not completed:
            reason = aborted_reason or ("turn_limit" if turns >= turn_limit else "incomplete")
            self.logger.emit(
                "battle_aborted",
                level="WARN",
                char_id=char_id,
                reason=reason,
                phase=(battle or {}).get("phase"),
                turns=turns,
                stalled_rounds=stalled_rounds,
                surrendered=surrendered,
                battle_id=(battle or {}).get("battleId") or (battle or {}).get("id"),
            )
            if reason != "ownership_mismatch":
                self._record_aborted_battle(char_id, battle, reason=reason)
            out = dict(battle or {})
            out["status"] = reason
            out["aborted"] = True
            out["aborted_reason"] = reason
            out["surrendered"] = surrendered
            out["server_completed"] = completed
            return out

        winner = (battle or {}).get("winner")
        if winner == "player":
            self.state.update(
                battles_won=int(self.state.data.get("battles_won", 0)) + 1,
                consecutive_losses=0,
                last_loss_at=0,
                loss_guard_handled_at=0,
            )
            self._save_active_char_state()
        elif winner:
            now_loss = int(time.time())
            self.state.update(
                battles_lost=int(self.state.data.get("battles_lost", 0)) + 1,
                consecutive_losses=int(self.state.data.get("consecutive_losses", 0)) + 1,
                last_loss_at=now_loss,
            )
            self._save_active_char_state()
        self.logger.emit("battle_completed", char_id=char_id, winner=winner, turns=turns)
        return battle or {}

    def _heal_at_fountain(self, char: dict[str, Any], max_wait_s: float = 45.0) -> dict[str, Any]:
        """Travel to LW-H0 Dawnglass Fountain (+5 HP/s free), stay still until recovered."""
        char_id = char["id"]
        # Evaluate dungeon-prep mode BEFORE travel/interact replaces `char` with a minimal Colyseus snapshot
        # (Colyseus snapshots omit questProgress/inventory, which would otherwise drop stop_hp from 100% -> 96%).
        dungeon_prep = self._is_dungeon_hp_prep_active(char)
        fountain = self.catalog.fountain
        f_map = str(fountain["mapId"])
        f_id = str(fountain["id"])
        f_approach = fountain["approach"]
        cur_map = str(char.get("currentMapId", "LW-H0"))

        if cur_map != f_map:
            self.client.travel_to_map(
                char_id,
                cur_map,
                f_map,
                self.catalog,
                current_pos=char.get("position"),
                goal_pos=f_approach,
                goal_adjacent=False,
                on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
            )
            char = self._hydrate_char(self.client.get_character(char_id))

        f_mdef = self.catalog.maps.get(f_map) or {}
        snap = self.client.approach_and_interact(
            char_id,
            f_id,
            f_approach,
            adjacent=False,
            current_pos=char.get("position"),
            map_width=int(f_mdef.get("width", 24)),
            map_height=int(f_mdef.get("height", 24)),
            blocked_positions=self._map_blocked_positions(f_map),
            blocked_edges=self.catalog.map_blocked_edges(f_map),
        )
        char = self._hydrate_char(snap.get("character") or self.client.get_character(char_id))
        self._persist_char_state(char)
        self.logger.emit(
            "fountain_heal_started",
            char_id=char_id,
            hp=char.get("hp"),
            max_hp=char.get("maxHp"),
            restoring=char.get("restoringHealth"),
        )

        deadline = time.monotonic() + max_wait_s
        while time.monotonic() < deadline:
            max_hp = max(1, int(char.get("maxHp", 115)))
            hp = int(char.get("hp", max_hp))
            stop_hp = dungeon_rules.fountain_stop_hp(max_hp, dungeon_prep=dungeon_prep)
            if hp >= stop_hp or not char.get("restoringHealth"):
                break
            if not self.scheduler.is_within_active_hours():
                break
            wait_s = self.scheduler.clamp_delay_to_active_window(2.1 + random.uniform(0.0, 1.0))
            if wait_s <= 0.0:
                break
            time.sleep(wait_s)
            char = self._hydrate_char(self.client.get_character(char_id))
        self._persist_char_state(
            char,
            consecutive_errors=0,
            last_error=None,
            last_error_screenshot=None,
        )
        self.logger.emit("fountain_heal_finished", char_id=char_id, hp=char.get("hp"), max_hp=char.get("maxHp"))
        return char

    def _dungeon_target_max_hp(self, char: dict[str, Any], rg: dict[str, Any]) -> int:
        """Compute effective Rootglass Max HP target (220 floor; 248 for Lv19+ or post-fail retry)."""
        eco = self.config.economy
        min_hp = int((rg or {}).get("minMaxHp") or 0)
        if min_hp <= 0:
            return 0
        level = int(char.get("level") or 1)
        bumps = dict(self.state.data.get("dungeon_fail_level_bump") or {})
        runs_failed = int(self.state.data.get("dungeon_runs_failed") or 0)
        if level >= 19 or int(bumps.get("rootglass") or 0) > 0 or runs_failed > 0:
            return max(min_hp, int(getattr(eco, "dungeon_target_max_hp", 248) or 248))
        return min_hp

    def _dungeon_vitality_weight(self, char: dict[str, Any]) -> Optional[float]:
        """Boost gear Vitality weight slightly when character needs Max HP for Rootglass gate/boss."""
        eco = self.config.economy
        if not bool(getattr(eco, "enable_dungeon_farm", True)):
            return None
        level = int(char.get("level") or 1)
        if level < 14:
            return None
        rg = (self._dungeon_defs() or {}).get("rootglass") or {}
        target_hp = self._dungeon_target_max_hp(char, rg)
        if target_hp <= 0:
            return None
        cur_max_hp = self._char_max_hp(char)
        if cur_max_hp > 0 and cur_max_hp < target_hp:
            return 0.95
        return None

    def _score_item_stats(
        self,
        item: dict[str, Any],
        primary_element: str,
        *,
        vitality_weight: Optional[float] = None,
    ) -> float:
        def_id = str(item.get("definitionId") or item.get("itemId") or "")
        item_def = self.catalog.items.get(def_id) or {}
        stats = effective_item_stats(item, item_def)
        vit_w = float(vitality_weight) if vitality_weight is not None else STAT_WEIGHTS["vitality"]
        score = 0.0
        for k, v in stats.items():
            val = float(v or 0)
            if k == primary_element:
                score += val * STAT_WEIGHTS[k]
            elif k == "vitality":
                score += val * vit_w
            elif k == "power":
                score += val * STAT_WEIGHTS["power"]
            elif k in STAT_WEIGHTS:
                score += val * 0.15
        return round(score, 2)

    def _inv_dust(self, char: dict[str, Any]) -> int:
        inv = char.get("inventory") or []
        return sum(
            int(i.get("quantity") or 0)
            for i in inv
            if (i.get("definitionId") or i.get("itemId")) == "memory_dust"
        )

    def _equipped_slot_scores(
        self,
        inv: list[dict[str, Any]],
        primary_element: str,
        *,
        vitality_weight: Optional[float] = None,
    ) -> dict[str, float]:
        equipped_scores: dict[str, float] = {}
        for item in inv:
            if not item.get("equipped"):
                continue
            def_id = str(item.get("definitionId") or item.get("itemId") or "")
            item_def = self.catalog.items.get(def_id) or {}
            slot = str(item.get("slot") or item_def.get("slot") or "")
            if not slot:
                continue
            equipped_scores[slot] = max(
                equipped_scores.get(slot, 0.0),
                self._score_item_stats(item, primary_element, vitality_weight=vitality_weight),
            )
        return equipped_scores

    def _item_dismantle_metadata(self, item: dict[str, Any]) -> dict[str, Any]:
        """Extract traceability metadata `{item_id, def_id, name, rarity}` for dismantle logs."""
        item_id = str(item.get("id") or "").strip()
        def_id = str(item.get("definitionId") or item.get("itemId") or "").strip()
        item_def = self.catalog.items.get(def_id) or {}
        name = str(item.get("name") or item_def.get("name") or def_id or "unknown")
        rarity = str(item.get("rarity") or item_def.get("rarity") or "common").strip().lower()
        return {
            "item_id": item_id,
            "def_id": def_id,
            "name": name,
            "rarity": rarity,
        }

    def _dismantle_protection_reason(
        self, item: dict[str, Any], item_def: Optional[dict[str, Any]] = None
    ) -> Optional[str]:
        """Defense-in-depth guardrail: return non-None reason if item MUST NEVER be auto-dismantled."""
        def_id = str(item.get("definitionId") or item.get("itemId") or "").strip()
        idef = item_def if item_def is not None else (self.catalog.items.get(def_id) or {})
        if item.get("equipped"):
            return "equipped"
        if item.get("favorite"):
            return "favorite"
        if item.get("cards") or item.get("insertedCards"):
            return "inserted_card"
        if item.get("bound") or idef.get("bound"):
            return "bound"
        if item.get("recyclable", idef.get("recyclable", True)) is False:
            return "non_recyclable"
        slot = str(item.get("slot") or idef.get("slot") or "").strip().lower()
        if slot in ("mount", "pet"):
            return "mount_or_pet"
        if market_rules.is_key_item(def_id, idef):
            return "key_item"
        if market_rules.is_boss_card(def_id, idef):
            return "boss_card"
        explicit_type = idef.get("type") or item.get("kind") or item.get("type")
        if explicit_type and str(explicit_type).strip().lower() != "equipment":
            return f"non_equipment:{str(explicit_type).strip().lower()}"
        if self.catalog.is_protected_quest_reward(def_id):
            return "quest_reward_protected"
        inst_rarity = str(item.get("rarity") or "").strip().lower()
        def_rarity = str(idef.get("rarity") or "").strip().lower()
        if is_protected_dismantle_rarity(inst_rarity):
            return f"rarity_protected:{inst_rarity}"
        if is_protected_dismantle_rarity(def_rarity):
            return f"rarity_protected:{def_rarity}"
        return None

    def _emit_dismantle_skipped_protected(
        self, char_id: str, skipped: list[dict[str, Any]]
    ) -> None:
        """Emit aggregated, throttled INFO log when protected rare+/quest-reward equipment is skipped."""
        if not skipped:
            return
        sig = tuple(
            sorted(
                f"{x.get('item_id','')}:{x.get('def_id','')}:{x.get('rarity','')}:{x.get('reason','')}"
                for x in skipped
            )
        )
        now_mono = time.monotonic()
        last_at = self._dismantle_protected_logged_at.get(sig, -1e9)
        if (now_mono - last_at) < self.DISMANTLE_PROTECTED_LOG_THROTTLE_S:
            return
        if len(self._dismantle_protected_logged_at) > 64:
            self._dismantle_protected_logged_at.clear()
        self._dismantle_protected_logged_at[sig] = now_mono
        self.logger.emit(
            "dismantle_skipped_protected",
            level="INFO",
            char_id=char_id,
            count=len(skipped),
            items=skipped,
        )

    def _pending_dismantle(
        self, char: dict[str, Any], primary_element: str
    ) -> list[tuple[Any, dict[str, Any]]]:
        """Return [(EquipmentDecision, item)] for junk equipment eligible for dismantling.

        Never mutates state; re-validates every guardrail through evaluate_equipment and
        V2.5 rare+/quest-reward hard barriers, respecting the 999 Memory Dust cap cumulatively.
        """
        inv = char.get("inventory") or []
        level = int(char.get("level", 1))
        dust = self._inv_dust(char)
        equipped_scores = self._equipped_slot_scores(inv, primary_element)
        seen_ids: set[str] = set()
        out: list[tuple[Any, dict[str, Any]]] = []
        skipped_protected: list[dict[str, Any]] = []
        for item in inv:
            def_id = str(item.get("definitionId") or item.get("itemId") or "")
            item_def = self.catalog.items.get(def_id) or {}
            is_equip = (
                bool(item.get("slot") or item_def.get("slot"))
                or item.get("kind") == "equipment"
                or item_def.get("type") == "equipment"
            )
            if not is_equip or item.get("equipped"):
                continue
            inst_id = str(item.get("id") or "").strip()
            if not inst_id or inst_id in seen_ids:
                continue
            slot = str(item.get("slot") or item_def.get("slot") or "")
            cur_slot_score = equipped_scores.get(slot, float(item.get("equippedSlotScore", 0.0)))
            dec = self.strategy.evaluate_equipment(
                item=item,
                primary_element=primary_element,
                current_equipped_score=cur_slot_score,
                current_dust=dust,
                player_level=level,
            )
            prot_reason = self._dismantle_protection_reason(item, item_def)
            if prot_reason is not None:
                if (
                    prot_reason == "quest_reward_protected"
                    or prot_reason.startswith("rarity_protected:")
                ) and dec.action not in ("keep_equip", "keep_future_upgrade", "keep_sell_market", "keep_reforge_candidate"):
                    meta = self._item_dismantle_metadata(item)
                    meta["reason"] = prot_reason
                    skipped_protected.append(meta)
                continue
            if dec.action == "dismantle" and dec.item_id == inst_id:
                seen_ids.add(inst_id)
                out.append((dec, item))
                dust += int(dec.expected_dust or 0)
        if skipped_protected:
            self._emit_dismantle_skipped_protected(str(char.get("id") or ""), skipped_protected)
        return out

    def _smithy_locations(self) -> list[tuple[str, dict[str, Any]]]:
        """Ordered candidate Smithy locations respecting learned smithy_mode."""
        outdoor = self.catalog.find_workshop("forgecrafter", prefer_outdoor=True)
        indoor = self.catalog.find_workshop("forgecrafter", prefer_outdoor=False)
        order: list[tuple[str, dict[str, Any]]] = []
        if str(self.state.data.get("smithy_mode") or "outdoor") == "indoor":
            cands = [indoor, outdoor]
        else:
            cands = [outdoor, indoor]
        for cand in cands:
            if cand and cand[0] and cand[1]:
                if str(cand[1].get("professionId", "")).lower() != "forgecrafter":
                    continue
                if all(cand[0] != x[0] for x in order):
                    order.append(cand)
        return order

    def _is_at_smithy(self, char: dict[str, Any]) -> bool:
        cur = str(char.get("currentMapId") or "")
        pos = char.get("position") or {}
        mode = str(self.state.data.get("smithy_mode") or "outdoor")
        for mid, ws in self._smithy_locations():
            if cur != mid:
                continue
            if str(ws.get("professionId", "")).lower() != "forgecrafter":
                continue
            is_indoor = str(mid).upper().startswith("DG-")
            if is_indoor:
                return True
            if mode == "indoor":
                return False
            ap = ws.get("approach") or {}
            if "x" in pos and "y" in pos and "x" in ap and "y" in ap:
                dist = abs(int(pos["x"]) - int(ap["x"])) + abs(int(pos["y"]) - int(ap["y"]))
                return dist <= 2
        return False

    def _travel_to_hub_and_refresh(
        self, char: dict[str, Any], hub: str
    ) -> dict[str, Any]:
        char_id = char["id"]
        cur = str(char.get("currentMapId") or "")
        if cur == hub:
            return char
        self.client.travel_to_map(
            char_id,
            cur,
            hub,
            self.catalog,
            current_pos=char.get("position"),
            on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
        )
        return self._hydrate_char(self.client.get_character(char_id))

    def _dismantle_batch_at_smithy(
        self, char: dict[str, Any], candidates: list[tuple[Any, dict[str, Any]]]
    ) -> dict[str, Any]:
        """Travel to a Smithy candidate and dismantle all candidate items in ONE batch request."""
        char_id = char["id"]
        if not candidates:
            return {"done": False, "reason": "no_candidates"}
        item_ids: list[str] = []
        batch_items: list[dict[str, Any]] = []
        blocked_protected: list[dict[str, Any]] = []
        seen_ids: set[str] = set()
        expected_dust = 0
        for dec, item in candidates:
            iid = str(getattr(dec, "item_id", "") or item.get("id") or "").strip()
            if not iid or iid in seen_ids:
                continue
            prot_reason = self._dismantle_protection_reason(item)
            if prot_reason is not None:
                meta = self._item_dismantle_metadata(item)
                if not meta["item_id"]:
                    meta["item_id"] = iid
                meta["reason"] = prot_reason
                blocked_protected.append(meta)
                continue
            seen_ids.add(iid)
            item_ids.append(iid)
            meta = self._item_dismantle_metadata(item)
            if not meta["item_id"]:
                meta["item_id"] = iid
            batch_items.append(meta)
            expected_dust += int(getattr(dec, "expected_dust", 0) or 0)
        if blocked_protected:
            self._emit_dismantle_skipped_protected(char_id, blocked_protected)
        if not item_ids:
            return {"done": False, "reason": "no_candidates"}
        smithy_locs = self._smithy_locations()
        cur_map = str(char.get("currentMapId") or "")
        # If already standing inside indoor forgecrafter map (e.g. DG-FORGE), try it first to avoid leaving unnecessarily
        if cur_map.upper().startswith("DG-") and any(m == cur_map for m, _ in smithy_locs):
            smithy_locs.sort(key=lambda pair: 0 if pair[0] == cur_map else 1)
        tried: list[str] = []
        for mid, ws in smithy_locs:
            try:
                char = self._travel_to_hub_and_refresh(char, str(mid))
            except Exception as exc:
                tried.append(mid)
                self.logger.emit(
                    "smithy_travel_failed", level="WARN", char_id=char_id,
                    map_id=mid, error=str(exc)[:200],
                )
                continue
            if str(char.get("currentMapId") or "") != str(mid):
                tried.append(mid)
                self.logger.emit(
                    "smithy_travel_failed", level="WARN", char_id=char_id,
                    map_id=mid, error=f"Arrived on {char.get('currentMapId')!r} instead of {mid!r}",
                )
                continue
            approach = ws.get("approach") or {}
            if "x" not in approach or "y" not in approach:
                continue
            mdef = self.catalog.maps.get(str(mid)) or {}
            try:
                self.client.move_to_position(
                    char_id,
                    approach,
                    current_pos=char.get("position"),
                    map_width=int(mdef.get("width", 24)),
                    map_height=int(mdef.get("height", 24)),
                    blocked_positions=self._map_blocked_positions(str(mid)),
                    blocked_edges=self.catalog.map_blocked_edges(str(mid)),
                )
            except Exception as exc:
                tried.append(mid)
                self.logger.emit(
                    "smithy_move_failed", level="WARN", char_id=char_id,
                    map_id=mid, error=str(exc)[:200],
                )
                continue
            self.scheduler.sleep_human()
            try:
                res = self.client.forge_dismantle(char_id, item_ids)
                dust_awarded = int(res.get("dust", expected_dust)) if isinstance(res, dict) else expected_dust
                mode = "indoor" if str(mid).upper().startswith("DG-") else "outdoor"
                self.state.update(
                    smithy_mode=mode,
                    items_dismantled=int(self.state.data.get("items_dismantled") or 0) + len(item_ids),
                    total_dust_dismantled=int(self.state.data.get("total_dust_dismantled") or 0) + dust_awarded,
                )
                self.logger.emit(
                    "dismantle_batch_done",
                    char_id=char_id,
                    map_id=mid,
                    item_ids=item_ids,
                    items=batch_items,
                    count=len(item_ids),
                    expected_dust=expected_dust,
                    dust=dust_awarded,
                )
                return {
                    "done": True,
                    "map": mid,
                    "item_ids": item_ids,
                    "items": batch_items,
                    "dust": dust_awarded,
                }
            except ApiHttpError as exc:
                body_up = (exc.body or "").upper()
                code_up = (exc.code or "").upper()
                tried.append(mid)
                if exc.status == 422 and (code_up == "WORKSHOP_REQUIRED" or "WORKSHOP_REQUIRED" in body_up):
                    self.logger.emit(
                        "smithy_workshop_required_fallback", level="WARN",
                        char_id=char_id, map_id=mid, next_candidates=[x[0] for x in smithy_locs if x[0] not in tried],
                    )
                    continue
                backoff_s = int(self.config.economy.smithy_backoff_s)
                self.state.update(smithy_cooldown_until=int(time.time()) + backoff_s)
                self.logger.emit(
                    "dismantle_batch_failed", level="WARN",
                    char_id=char_id, map_id=mid, item_ids=item_ids, items=batch_items,
                    count=len(item_ids), backoff_s=backoff_s, error=str(exc)[:240],
                )
                return {"done": False, "reason": "api_error", "error": str(exc)[:240]}
            except Exception as exc:
                backoff_s = int(self.config.economy.smithy_backoff_s)
                self.state.update(smithy_cooldown_until=int(time.time()) + backoff_s)
                self.logger.emit(
                    "dismantle_batch_failed", level="WARN",
                    char_id=char_id, map_id=mid, item_ids=item_ids, items=batch_items,
                    count=len(item_ids), backoff_s=backoff_s, error=str(exc)[:240],
                )
                return {"done": False, "reason": "exception"}
        # Both candidates rejected (or could not travel/move): back off so we do not loop every cycle.
        self.state.update(smithy_cooldown_until=int(time.time()) + int(self.config.economy.smithy_backoff_s))
        self.logger.emit(
            "dismantle_cooldown_set", level="ERROR", char_id=char_id,
            tried=tried, backoff_s=int(self.config.economy.smithy_backoff_s),
            reason="Smithy dismantle rejected at all candidate locations",
        )
        return {"done": False, "reason": "cooldown_set"}

    def _bag_used_and_cap(self, char: dict[str, Any]) -> tuple[int, int]:
        return bag_used_and_cap(
            char,
            base_capacity=int(self.config.economy.bag_capacity_base),
        )

    def _town_hub_routine(
        self, char: dict[str, Any], primary_element: str, *, proactive_trip: bool
    ) -> dict[str, Any]:
        """Run Town Hub batcher at LW-H0: heal -> Smithy dismantle batch -> Bank deposit."""
        char_id = char["id"]
        eco = self.config.economy
        hub = str(eco.town_hub_map)
        tended: list[str] = []
        try:
            char = self._travel_to_hub_and_refresh(char, hub)
        except Exception as exc:
            if proactive_trip:
                self.state.update(last_town_trip_at=int(time.time()))
            self.logger.emit(
                "town_hub_travel_failed", level="WARN", char_id=char_id,
                hub=hub, error=str(exc)[:200],
            )
            return {"status": "failed_travel", "tended": tended, "error": str(exc)[:200]}
        if proactive_trip:
            self.state.update(last_town_trip_at=int(time.time()))
        self._persist_char_state(char)
        if str(char.get("currentMapId") or "") != hub:
            return {"status": "failed_travel", "tended": tended}

        # (a) top up HP at the free Fountain when not near full
        # Synchronize with dungeon_can_enter (98%) when character is preparing for a solo dungeon.
        max_hp = max(1, int((char.get("derivedStats") or {}).get("maxHp", char.get("maxHp", 115))))
        hp = int(char.get("hp", max_hp))
        dungeon_prep = self._is_dungeon_hp_prep_active(char)
        if hp < dungeon_rules.town_hp_topup_threshold(max_hp, dungeon_prep=dungeon_prep):
            try:
                char = self._heal_at_fountain(char)
                tended.append("heal")
            except Exception as exc:
                self.logger.emit(
                    "town_hub_fountain_failed", level="WARN", char_id=char_id, error=str(exc)[:200],
                )

        # (b) batch dismantle at Smithy
        now = int(time.time())
        cooldown_until = int(self.state.data.get("smithy_cooldown_until") or 0)
        cands = self._pending_dismantle(char, primary_element)
        if cands and now >= cooldown_until:
            res = self._dismantle_batch_at_smithy(char, cands)
            char = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(char)
            if res.get("done"):
                tended.append("dismantle")

        # (c) sweep gold into Account Bank via the Bank service (ensure we are back on bank map, e.g. after DG-FORGE)
        is_alt = self._is_alt_character(char_id)
        keep_pocket = int(eco.alt_keep_pocket_gold) if is_alt else int(eco.keep_pocket_gold)
        min_bank_gold = int(eco.alt_min_gold_deposit) if is_alt else int(eco.min_bank_deposit_gold)
        gold = int(char.get("gold", 0) or 0)
        at_bank = False
        if gold >= min_bank_gold + keep_pocket:
            svc = self.catalog.find_service("dawnglass-bank", preferred_maps=[hub])
            if svc and svc[0] and isinstance(svc[1].get("approach"), dict) and "x" in svc[1]["approach"] and "y" in svc[1]["approach"]:
                bank_map = str(svc[0])
                try:
                    if str(char.get("currentMapId") or "") != bank_map:
                        char = self._travel_to_hub_and_refresh(char, bank_map)
                        self._persist_char_state(char)
                    if str(char.get("currentMapId") or "") != bank_map:
                        raise RuntimeError(f"Not on bank map {bank_map} (current={char.get('currentMapId')})")
                    # Re-check gold after potential refresh so deposit never exceeds current pocket gold
                    gold = int(char.get("gold", 0) or 0)
                    deposit = gold - keep_pocket
                    if deposit >= min_bank_gold and deposit > 0:
                        mdef_bank = self.catalog.maps.get(bank_map) or {}
                        self.client.move_to_position(
                            char_id,
                            svc[1]["approach"],
                            current_pos=char.get("position"),
                            map_width=int(mdef_bank.get("width", 24)),
                            map_height=int(mdef_bank.get("height", 24)),
                            blocked_positions=self._map_blocked_positions(bank_map),
                            blocked_edges=self.catalog.map_blocked_edges(bank_map),
                        )
                        at_bank = True
                        self.scheduler.sleep_human()
                        bank_res = self.client.bank_gold(char_id, "deposit", deposit)
                        bank_gold = None
                        if isinstance(bank_res, dict):
                            if bank_res.get("bankGold") is not None:
                                bank_gold = bank_res.get("bankGold")
                            elif isinstance(bank_res.get("bank"), dict) and bank_res["bank"].get("gold") is not None:
                                bank_gold = bank_res["bank"].get("gold")
                        if bank_gold is not None:
                            self.state.update(last_bank_gold=int(bank_gold))
                            self.account_state.update(bank_gold_snapshot=int(bank_gold))
                        self.logger.emit(
                            "bank_gold_deposited", char_id=char_id, amount=deposit, bank_gold=bank_gold,
                        )
                        tended.append("bank")
                        char = self._hydrate_char(self.client.get_character(char_id))
                        self._persist_char_state(char)
                except Exception as exc:
                    self.logger.emit(
                        "bank_gold_deposit_skipped", level="WARN", char_id=char_id, error=str(exc)[:200],
                    )

        if is_alt:
            try:
                moved = self._alt_bank_item_sweep(char, char_id, already_at_bank=at_bank)
                if moved:
                    tended.append("bank_items")
                    at_bank = True
                # Refresh position if alt sweep walked to Bank (even when 0 items moved)
                char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(char)
            except Exception as exc:
                self.logger.emit(
                    "alt_bank_item_sweep_failed", level="WARN", char_id=char_id, error=str(exc)[:200],
                )

        # (c2.5) V2.4: When Bank is near-full and current char has free bag slots, consolidate Bank stacks
        # (zero-bag-slot merge into existing bag stack or liquid sellable lots) to open Bank slots cleanly.
        try:
            char, consolidated_n, moved_cons = self._consolidate_bank_slots_if_tight(
                char, char_id, already_at_bank=at_bank
            )
            if moved_cons:
                at_bank = True
            if consolidated_n > 0:
                tended.append("bank_consolidate")
        except Exception as exc:
            self.logger.emit(
                "bank_slot_consolidate_failed", level="INFO", char_id=char_id, error=str(exc)[:180],
            )

        # (c3) Free critically full bag slots (<2 free) into shared Bank for BOTH main and alt
        used_bag, cap_bag = self._bag_used_and_cap(char)
        if (cap_bag - used_bag) < 2:
            try:
                q_res = market_rules.active_quest_reserved_defs(
                    char.get("questProgress"), self.catalog.quests, self.catalog.recipes
                )
                craft_res = self._self_supply_craft_reserved_defs(char, quest_reserved=q_res)
                moved_ov, moved_to_bank = self._free_bag_slots_to_bank(
                    char,
                    char_id,
                    target_free_slots=int(getattr(eco, "bag_overflow_target_free_slots", 4)),
                    already_at_bank=at_bank,
                    craft_reserved_defs=craft_res,
                )
                if moved_to_bank:
                    at_bank = True
                if moved_ov > 0:
                    tended.append("bank_overflow")
                # V2.4: ALWAYS refresh char when moved_to_bank is True (even if moved_ov == 0!) so
                # char["position"] reflects Bank (6,18) instead of stale Market (8,6) -> prevents MARKET_TOO_FAR!
                if moved_ov > 0 or moved_to_bank:
                    char = self._hydrate_char(self.client.get_character(char_id))
                    self._persist_char_state(char)
            except Exception as exc:
                self.logger.emit(
                    "bag_overflow_bank_skipped", level="WARN", char_id=char_id, error=str(exc)[:200],
                )
            used_bag, cap_bag = self._bag_used_and_cap(char)
            if (cap_bag - used_bag) < 2:
                char, freed_e = self._consume_energy_meal_for_bag_space(char, char_id)
                if freed_e:
                    tended.append("bag_energy_meal")

        # (c4) While already standing at Bank on Main, withdraw any needed solo dungeon key from Bank
        # V3.2: Skip Bank key probe while the dungeon is on fail cooldown (prevents dungeon_key_not_found_in_bank spam)
        if not is_alt and at_bank and bool(getattr(eco, "enable_dungeon_farm", True)):
            cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
            now_cd = int(time.time())
            for did, dcfg in (self._dungeon_defs() or {}).items():
                if not isinstance(dcfg, dict) or not bool(dcfg.get("soloAllowed", False)):
                    continue
                if now_cd < int(cooldowns.get(did) or 0):
                    continue
                dkeys = tuple(str(k) for k in (dcfg.get("keys") or []) if str(k))
                if not dkeys or dungeon_rules.count_items(char.get("inventory"), dkeys) > 0:
                    continue
                exp_qid = str(dcfg.get("expeditionQuest") or "")
                exp_st = self._quest_status(char, exp_qid) if exp_qid else "missing"
                qkey = str(dcfg.get("questKey") or "")
                key_done = bool(qkey and self._quest_status(char, qkey) == "complete")
                if exp_st == "complete" and not bool(getattr(eco, "dungeon_allow_rootglass_repeat", False)):
                    continue
                if not (exp_st in ("active", "available") or key_done or exp_st == "complete"):
                    continue
                try:
                    char, ok_w, st_w = self._withdraw_dungeon_key_from_bank(
                        char, char_id, did, dkeys, already_at_bank=True
                    )
                    if ok_w and st_w == "withdrawn":
                        tended.append("bank_key_withdraw")
                except Exception as exc:
                    self.logger.emit(
                        "dungeon_key_withdraw_failed", level="WARN",
                        char_id=char_id, dungeon=did, error=str(exc)[:200],
                    )
                break

        # (d) Craft arbitrage: profitable crafting (no auto-buy, profit-only guards)
        if bool(eco.enable_craft_arbitrage):
            try:
                cres = self._craft_arbitrage_at_hub(char, primary_element)
                if int(cres.get("executed") or 0) > 0:
                    tended.append("craft")
                    self.logger.emit(
                        "craft_arbitrage_summary", char_id=char_id,
                        executed=cres.get("executed"), net_profit=cres.get("net_profit"),
                    )
                if int(cres.get("executed") or 0) > 0 or cres.get("moved"):
                    char = self._hydrate_char(self.client.get_character(char_id))
                    self._persist_char_state(char)
            except Exception as exc:
                self.logger.emit(
                    "craft_arbitrage_step_failed", level="WARN", char_id=char_id, error=str(exc)[:240],
                )

        # (e) Market: events/deliveries sync + list sellable candidates near market service
        if bool(eco.enable_market_selling):
            try:
                if str(char.get("currentMapId") or "") != hub:
                    char = self._travel_to_hub_and_refresh(char, hub)
                    self._persist_char_state(char)
                mres = self._market_sync_and_sell(char, primary_element)
                if mres.get("ok"):
                    tended.append("market")
                    self._chars_needing_market_hub.discard(str(char_id))
                    try:
                        other_mres = self._sync_other_chars_market_maintenance(char)
                        if (
                            int(other_mres.get("events_acked") or 0) > 0
                            or int(other_mres.get("canceled") or 0) > 0
                            or int(other_mres.get("recoveries") or 0) > 0
                        ):
                            tended.append("other_chars_market")
                    except Exception as exc_other:
                        self.logger.emit(
                            "other_chars_market_maintenance_failed",
                            level="WARN",
                            char_id=char_id,
                            error=str(exc_other)[:240],
                        )
            except Exception as exc:
                self.market_state.update(last_market_sync_at=int(time.time()))
                self.logger.emit(
                    "market_sync_failed", level="WARN", char_id=char_id, error=str(exc)[:240],
                )
        return {"status": "ok", "tended": tended}

    def _char_has_pending_market_maintenance(self, char_id: str, now: int) -> bool:
        """Return True if char_id has deferred remote market maintenance or stale listings (>=36h) in meta."""
        eco = self.config.economy
        if not bool(getattr(eco, "enable_market_selling", True)):
            return False
        cid = str(char_id or "").strip()
        if not cid:
            return False
        if cid in self._chars_needing_market_hub:
            return True
        stale_illiquid_h = float(getattr(eco, "market_stale_illiquid_cancel_hours", 36.0))
        max_reprices = int(getattr(eco, "market_max_reprices_per_item", 2) or 2)
        meta_all = self.market_state.data.get("listing_meta") or {}
        item_reprices = self.market_state.data.get("item_reprice_counts") or {}
        if not isinstance(meta_all, dict):
            return False
        for meta in meta_all.values():
            if not isinstance(meta, dict):
                continue
            if str(meta.get("char_id") or "") != cid:
                continue
            listed_at = int(meta.get("listed_at") or 0)
            if listed_at <= 0:
                continue
            age_h = (now - listed_at) / 3600.0
            if age_h < stale_illiquid_h:
                continue
            item_id = str(meta.get("item_id") or "")
            prior_count = max(
                int(meta.get("reprice_count") or 0),
                int(item_reprices.get(item_id, 0)) if item_id else 0,
            )
            if prior_count < max_reprices:
                return True
        return False

    def _maybe_town_hub(
        self, char: dict[str, Any], primary_element: str
    ) -> Optional[dict[str, Any]]:
        """Decide whether to run the town hub routine: opportunistic in LW-H0 or proactive trip."""
        eco = self.config.economy
        hub = str(eco.town_hub_map)
        cur = str(char.get("currentMapId") or "")
        if self._find_dungeon_by_map(cur)[0]:
            return None
        now = int(time.time())
        cooldown_until = int(self.state.data.get("smithy_cooldown_until") or 0)
        cands = self._pending_dismantle(char, primary_element)
        actionable_cands = cands if now >= cooldown_until else []
        gold = int(char.get("gold", 0) or 0)
        cid_str = str(char.get("id") or "")
        is_alt = self._is_alt_character(cid_str)
        proactive_bank_threshold = int(eco.min_bank_deposit_gold) + int(eco.keep_pocket_gold)
        need_bank = gold >= proactive_bank_threshold
        used, cap = self._bag_used_and_cap(char)
        need_bag_overflow_bank = (
            (cap - used) < 2
            and not self._bag_overflow_on_cooldown(cid_str, used)
            and bool(self._bag_overflow_candidates(char, cid_str))
        )
        if cur == hub:
            need_bank_in_hub = (
                gold >= (int(eco.alt_min_gold_deposit) + int(eco.alt_keep_pocket_gold))
                if is_alt else need_bank
            )
            need_alt_bank_items = (
                is_alt
                and now >= int(self._alt_bank_items_skip_until)
                and bool(alt_rules.precious_item_ids_for_bank(char, self.catalog.items))
            )
            market_due = False
            if bool(eco.enable_market_selling):
                last_mkt = int(self.market_state.data.get("last_market_sync_at") or 0)
                sync_interval = max(60, int(eco.town_hub_min_interval_s))
                market_due = (now - last_mkt) >= sync_interval or last_mkt > now + 300
            if actionable_cands or need_bank_in_hub or need_alt_bank_items or need_bag_overflow_bank or market_due:
                return self._town_hub_routine(char, primary_element, proactive_trip=False)
            return None
        need_market_maintenance = self._char_has_pending_market_maintenance(cid_str, now)
        if not (actionable_cands or need_bank or need_bag_overflow_bank or need_market_maintenance):
            return None
        bag_full = used >= (cap - int(eco.bag_free_slots_reserve))
        bag_full_with_junk = bag_full and bool(actionable_cands)
        enough_junk = len(actionable_cands) >= int(eco.dismantle_batch_min_items)
        if not (enough_junk or bag_full_with_junk or need_bank or need_bag_overflow_bank or need_market_maintenance):
            return None
        last_trip = int(self.state.data.get("last_town_trip_at") or 0)
        if 0 <= (now - last_trip) < int(eco.town_hub_min_interval_s) and not bag_full_with_junk:
            return None
        self.logger.emit(
            "town_trip_start",
            char_id=char["id"],
            junk_items=len(actionable_cands),
            bag_used=used,
            bag_cap=cap,
            need_bank=need_bank,
        )
        return self._town_hub_routine(char, primary_element, proactive_trip=True)

    # --- Phase 1B: Market selling / price intel / deliveries -----------------

    def _market_equipment_candidates(
        self, char: dict[str, Any], primary_element: str, reserved_defs: set[str]
    ) -> list[Any]:
        inv = char.get("inventory") or []
        level = int(char.get("level") or 1)
        dust = self._inv_dust(char)
        equipped_scores = self._equipped_slot_scores(inv, primary_element)
        seen_ids: set[str] = set()
        out: list[Any] = []
        for item in inv:
            def_id = str(item.get("definitionId") or item.get("itemId") or "")
            item_def = self.catalog.items.get(def_id) or {}
            is_equip = (
                bool(item.get("slot") or item_def.get("slot"))
                or item.get("kind") == "equipment"
                or item_def.get("type") == "equipment"
            )
            inst_id = str(item.get("id") or "").strip()
            if not is_equip or not inst_id or inst_id in seen_ids:
                continue
            if market_rules.is_never_sell(item, item_def, reserved_defs=reserved_defs):
                continue
            slot = str(item.get("slot") or item_def.get("slot") or "")
            cur_slot_score = equipped_scores.get(slot, float(item.get("equippedSlotScore", 0.0)))
            dec = self.strategy.evaluate_equipment(
                item=item,
                primary_element=primary_element,
                current_equipped_score=cur_slot_score,
                current_dust=dust,
                player_level=level,
            )
            if dec.action != "keep_sell_market":
                continue
            min_total = market_rules.equipment_min_price(item, item_def, level)
            seen_ids.add(inst_id)
            out.append(market_rules.ListingCandidate(
                item_id=inst_id,
                definition_id=def_id,
                quantity=1,
                category="equipment",
                rarity=str(item.get("rarity") or item_def.get("rarity") or "common"),
                min_total=min_total,
                reason=dec.reason,
            ))
        return out

    def _find_inventory_item(self, char: dict[str, Any], item_id: str) -> Optional[dict[str, Any]]:
        for item in char.get("inventory") or []:
            if str(item.get("id")) == str(item_id):
                return item
        return None

    @staticmethod
    def _compact_market_resp(mresp: Optional[dict[str, Any]]) -> dict[str, Any]:
        """Keep a lightweight snapshot of active offers for TTL cache reuse."""
        if not isinstance(mresp, dict):
            return {"catalog": [], "equipment": []}
        compact_eq = []
        for o in (mresp.get("equipment") or [])[:40]:
            if not isinstance(o, dict):
                continue
            it = o.get("item") if isinstance(o.get("item"), dict) else {}
            compact_eq.append({
                "id": o.get("id"),
                "status": o.get("status", "ACTIVE"),
                "totalPrice": o.get("totalPrice"),
                "item": {"cardSlots": int(it.get("cardSlots", o.get("cardSlots", 0)) or 0)},
            })
        compact_cat = []
        for entry in (mresp.get("catalog") or [])[:10]:
            if not isinstance(entry, dict):
                continue
            compact_offers = []
            for of in (entry.get("offers") or [])[:20]:
                if not isinstance(of, dict):
                    continue
                ls = of.get("listing") if isinstance(of.get("listing"), dict) else {}
                compact_offers.append({
                    "quantity": of.get("quantity", ls.get("quantity")),
                    "totalPrice": of.get("totalPrice", ls.get("totalPrice")),
                    "unitPrice": of.get("unitPrice", ls.get("unitPrice")),
                    "listing": {
                        "id": ls.get("id"),
                        "status": ls.get("status", "ACTIVE"),
                        "quantity": ls.get("quantity"),
                        "totalPrice": ls.get("totalPrice"),
                        "unitPrice": ls.get("unitPrice"),
                    },
                })
            compact_cat.append({
                "definitionId": entry.get("definitionId"),
                "offers": compact_offers,
            })
        return {"catalog": compact_cat, "equipment": compact_eq}

    def _get_cached_market_intel(
        self, def_id: str, ttl_s: int
    ) -> Optional[tuple[dict[str, Any], dict[str, Any]]]:
        if ttl_s <= 0:
            return None
        cache = self.market_state.data.get("price_cache") or {}
        entry = cache.get(def_id)
        if not isinstance(entry, dict):
            return None
        fetched_at = int(entry.get("fetched_at") or 0)
        now = int(time.time())
        if fetched_at <= 0 or not (0 <= (now - fetched_at) < ttl_s):
            return None
        prices = entry.get("prices")
        mresp = entry.get("market_resp")
        if isinstance(prices, dict) and isinstance(mresp, dict):
            return prices, mresp
        return None

    def _store_price_snapshot(
        self,
        def_id: str,
        prices: dict[str, Any],
        quote: Any,
        *,
        market_resp: Optional[dict[str, Any]] = None,
        persist: bool = True,
    ) -> None:
        cache = dict(self.market_state.data.get("price_cache") or {})
        p = prices if isinstance(prices, dict) else {}
        entry: dict[str, Any] = {
            "fetched_at": int(time.time()),
            "lowest": p.get("lowest"),
            "week": p.get("week"),
            "month": p.get("month"),
            "volume": p.get("volume", 0),
            "prices": {
                "lowest": p.get("lowest"),
                "week": p.get("week"),
                "month": p.get("month"),
                "volume": p.get("volume", 0),
            },
            "quote": {
                "ok": bool(getattr(quote, "ok", False)),
                "target_total": int(getattr(quote, "target_total", 0)),
                "floor_total": int(getattr(quote, "floor_total", 0)),
                "reason": getattr(quote, "reason", ""),
            },
        }
        if market_resp is not None:
            entry["market_resp"] = self._compact_market_resp(market_resp)
        cache[def_id] = entry
        self.market_state.data["price_cache"] = cache
        if persist:
            self.market_state.update(price_cache=cache)

    def _invalidate_price_cache(self, def_id: str, *, persist: bool = False) -> None:
        cache = dict(self.market_state.data.get("price_cache") or {})
        if def_id in cache:
            cache.pop(def_id, None)
            self.market_state.data["price_cache"] = cache
            if persist:
                self.market_state.update(price_cache=cache)

    def _emit_market_skip_throttled(
        self,
        char_id: str,
        def_id: str,
        qty: int,
        reason: str,
        **extra: Any,
    ) -> None:
        """Throttle identical market_listing_skipped log spam per (char_id, def_id, reason)."""
        cooldown = float(getattr(self.config.economy, "market_skip_log_cooldown_s", 1800) or 0)
        key = (str(char_id), str(def_id), str(reason))
        now_m = time.monotonic()
        last = float(self._market_skip_logged_at.get(key, 0.0) or 0.0)
        if cooldown > 0 and last > 0 and (now_m - last) < cooldown:
            return
        self._market_skip_logged_at[key] = now_m
        self.logger.emit(
            "market_listing_skipped",
            def_id=def_id,
            qty=qty,
            reason=reason,
            **extra,
        )

    def _maybe_cancel_overpriced_listing(
        self,
        char: dict[str, Any],
        char_id: str,
        listings: list[dict[str, Any]],
        *,
        proactive_stale_only: bool = False,
        price_lookup_char_id: Optional[str] = None,
        raise_on_too_far: bool = False,
        max_cancels: Optional[int] = None,
    ) -> bool:
        """Cancel up to `max_cancels` old listings that are overpriced vs floor/week, stale >36h above 2x floor, or dead.

        Anti-spam guardrails:
        - Normal floor undercut repricing requires age >= market_reprice_min_age_hours (72h)
        - Severely overpriced vs realized week avg (vol>=5, price > week*qty*1.35) or
          equipment (> week*premium*2.5) requires age >= market_stale_overpriced_cancel_hours (24h)
        - Stale (>36h) above floor (floor > 0, price > floor*2.0) cancels with `stale_above_floor` even when cap not full
        - Dead zero-volume/no-week/missing-data/thin-volume overpriced listings require age >= market_stale_illiquid_cancel_hours (36h)
        - Stale (>36h) cancels are allowed even when bag is full (routes to recoveries / overflow bank);
          non-stale repricing still protects >=1 free bag slot (>=2 if proactive_stale_only & non-stackable).
        - Bounded per-trip cap (`market_max_cancels_per_trip`), atomic checkpoint after each cancel, stop on >=2 failures.
        """
        self._last_canceled_listing_id = None
        self._last_canceled_listing_ids = []
        self._last_canceled_count = 0
        eco = self.config.economy
        lookup_cid = str(price_lookup_char_id or char_id)
        now = int(time.time())
        used, cap = self._bag_used_and_cap(char)
        free_bag = max(0, cap - used)
        allow_stale_bag_full = bool(getattr(eco, "market_stale_cancel_allow_bag_full", True))
        if free_bag < 1 and not allow_stale_bag_full:
            return False
        cancel_limit = max(
            1,
            int(
                max_cancels
                if max_cancels is not None
                else (getattr(eco, "market_max_cancels_per_trip", 4) or 1)
            ),
        )
        bag_stackable_defs: set[str] = set()
        for it in char.get("inventory") or []:
            if isinstance(it, dict) and not it.get("equipped"):
                d_it = str(it.get("definitionId") or it.get("itemId") or "")
                idef_it = self.catalog.items.get(d_it) or {}
                if d_it and str(idef_it.get("type") or "").lower() in ("resource", "consumable"):
                    bag_stackable_defs.add(d_it)
        meta_all = dict(self.market_state.data.get("listing_meta") or {})
        item_reprices = dict(self.market_state.data.get("item_reprice_counts") or {})
        min_reprice_h = float(eco.market_reprice_min_age_hours)
        stale_over_h = float(getattr(eco, "market_stale_overpriced_cancel_hours", 24.0))
        stale_illiquid_h = float(getattr(eco, "market_stale_illiquid_cancel_hours", 36.0))
        stale_floor_ratio = float(getattr(eco, "market_stale_above_floor_ratio", 1.0) or 1.0)
        min_wk_vol = int(getattr(eco, "market_overpriced_week_min_volume", 5) or 5)
        canceled_ids: list[str] = []
        consecutive_failures = 0

        for listing in listings:
            if len(canceled_ids) >= cancel_limit:
                break
            if str(listing.get("status", "ACTIVE")).upper() != "ACTIVE":
                continue
            lid = str(listing.get("id") or "")
            meta = meta_all.get(lid)
            if not isinstance(meta, dict):
                # Fallback synthesis from live listing payload (e.g. untracked legacy listing)
                raw_created = listing.get("createdAt") or listing.get("created_at")
                item_l = listing.get("item") if isinstance(listing.get("item"), dict) else {}
                def_l = str(item_l.get("definitionId") or item_l.get("itemId") or "")
                if not raw_created or not def_l:
                    continue
                created_ts, _ = self._parse_market_event_ts(raw_created, 0)
                if created_ts <= 0:
                    continue
                meta = {
                    "char_id": str(char_id),
                    "def_id": def_l,
                    "item_id": str(item_l.get("id") or ""),
                    "qty": int(listing.get("quantity") or item_l.get("quantity") or 1),
                    "total_price": int(listing.get("totalPrice") or 0),
                    "listed_at": created_ts,
                    "reprice_count": 0,
                }
            listed_at = int(meta.get("listed_at") or 0)
            age_h = (now - listed_at) / 3600.0 if listed_at > 0 else 0.0
            earliest_h = min(min_reprice_h, stale_over_h, stale_illiquid_h)
            if age_h < earliest_h:
                continue
            item_id = str(meta.get("item_id") or "")
            prior_count = max(
                int(meta.get("reprice_count") or 0),
                int(item_reprices.get(item_id, 0)) if item_id else 0,
            )
            if prior_count >= int(eco.market_max_reprices_per_item):
                continue
            def_id = str(meta.get("def_id") or "")
            if not def_id:
                continue
            # If bag is full/tight and listing is NOT even >36h stale, skip before doing API lookups
            non_stale_bag_blocked = (
                free_bag < 1
                or (proactive_stale_only and free_bag < 2 and def_id not in bag_stackable_defs)
            )
            if non_stale_bag_blocked and (not allow_stale_bag_full or age_h <= stale_illiquid_h):
                continue
            mresp: dict[str, Any] = {}
            try:
                m_raw = self.client.market_definition(lookup_cid, def_id)
                if isinstance(m_raw, dict):
                    mresp = m_raw
            except ApiHttpError as exc:
                if self._is_market_too_far_error(exc):
                    if raise_on_too_far:
                        raise
                    return len(canceled_ids) > 0
                mresp = {}
            except Exception:
                mresp = {}

            prices_info: Optional[dict[str, Any]] = None
            prices_fetch_ok = False
            try:
                p_raw = self.client.market_prices(lookup_cid, def_id)
                prices_fetch_ok = True
                if isinstance(p_raw, dict):
                    prices_info = p_raw
            except Exception:
                prices_info = None
                prices_fetch_ok = False

            qty = int(meta.get("qty") or listing.get("quantity") or 1)
            item_def = self.catalog.items.get(def_id) or {}
            is_equip = (
                str(item_def.get("type", "")).lower() == "equipment"
                or bool(item_def.get("slot"))
                or bool((listing.get("item") or {}).get("slot"))
                or bool(mresp.get("equipment"))
            )
            floor = 0
            card_slots_val = 0
            if is_equip:
                raw_eq_offers = mresp.get("equipment") or []
                active_eq = [
                    o for o in raw_eq_offers
                    if isinstance(o, dict)
                    and str(o.get("status", "ACTIVE")).upper() == "ACTIVE"
                    and str(o.get("id") or "") != lid
                    and int(o.get("totalPrice") or 0) > 0
                ]
                listing_item = listing.get("item") if isinstance(listing.get("item"), dict) else {}
                card_slots_raw = meta.get("card_slots", listing_item.get("cardSlots"))
                if card_slots_raw is not None:
                    card_slots_val = int(card_slots_raw or 0)
                    active_eq = [
                        o for o in active_eq
                        if int((o.get("item") or {}).get("cardSlots", o.get("cardSlots", 0)) or 0) == card_slots_val
                    ]
                prices_list = [int(o["totalPrice"]) for o in active_eq]
                if prices_list:
                    floor = min(prices_list)
            else:
                cat_offers = [
                    o for o in market_rules._flatten_catalog_offers(mresp, def_id)
                    if o.get("id") != lid
                ]
                exact_totals = [o["totalPrice"] for o in cat_offers if o["quantity"] == qty and o["totalPrice"] > 0]
                if exact_totals:
                    floor = min(exact_totals)
                else:
                    units = [o["unitPrice"] for o in cat_offers if o["unitPrice"] > 0]
                    if units:
                        floor = int(round(min(units) * qty))

            current_price = int(meta.get("total_price") or listing.get("totalPrice") or 0)
            price_cache = self.market_state.data.get("price_cache") or {}
            cached_entry = price_cache.get(def_id) if isinstance(price_cache, dict) else None
            cached_vol = int(cached_entry.get("volume") or 0) if isinstance(cached_entry, dict) else 0
            cached_wk = market_rules._pos_float(cached_entry.get("week")) if isinstance(cached_entry, dict) else None
            has_cached_intel = isinstance(cached_entry, dict) and (cached_vol > 0 or cached_wk is not None)
            has_market_offers = bool(mresp.get("equipment")) or bool(mresp.get("catalog"))
            cancel_reason = ""
            # 1) Normal floor undercut check (72h minimum age)
            if (
                not proactive_stale_only
                and age_h >= min_reprice_h
                and floor > 0
                and current_price > floor * float(eco.market_reprice_overpriced_ratio)
            ):
                cancel_reason = "overpriced_vs_floor"
            # 2) Realized week-avg overprice or dead zero-volume check (requires live price intel)
            elif isinstance(prices_info, dict) and "volume" in prices_info:
                vol = int(prices_info.get("volume") or 0)
                wk = market_rules._pos_float(prices_info.get("week"))
                low_p = market_rules._pos_float(prices_info.get("lowest"))
                if (wk is None or cached_vol <= 0) and vol <= 0 and age_h >= stale_illiquid_h:
                    cancel_reason = "stale_zero_volume"
                elif wk is not None and age_h > stale_over_h:
                    if is_equip:
                        prem = 1.8 if card_slots_val == 2 else (3.0 if card_slots_val >= 3 else 1.0)
                        if current_price > wk * prem * 2.5:
                            cancel_reason = "overpriced_vs_week_equip"
                    elif vol >= min_wk_vol and current_price > wk * qty * 1.35:
                        cancel_reason = "overpriced_vs_week"
                # V3.9: Stale (>36h, never repriced) fallback when price/volume is missing/zero or thin-volume overpriced
                if not cancel_reason and age_h > stale_illiquid_h and prior_count == 0:
                    if prices_info.get("volume") is None or (vol <= 0 and cached_vol <= 0):
                        cancel_reason = "stale_no_market_data"
                    elif wk is None and low_p is None and cached_wk is None:
                        cancel_reason = "stale_no_market_data"
                    elif 0 < vol < min_wk_vol and (
                        (wk is not None and current_price > wk * qty * 1.35)
                        or (low_p is not None and current_price > low_p * qty * 2.0)
                    ):
                        cancel_reason = "stale_low_volume_overpriced"
            # 3) V3.9: Fallback when lot is >36h, reprice_count==0, and price/volume data is absent
            elif age_h > stale_illiquid_h and prior_count == 0:
                if prices_fetch_ok or (not has_cached_intel and not has_market_offers):
                    cancel_reason = "stale_no_market_data"

            # 4) V4.1: Stale (>36h) at/above live floor (price >= floor * ratio), or missing competing floor (floor==0, never repriced)
            if not cancel_reason and age_h > stale_illiquid_h:
                if floor > 0 and current_price >= floor * stale_floor_ratio:
                    cancel_reason = "stale_above_floor"
                elif floor == 0 and prior_count == 0 and (prices_fetch_ok or (not has_cached_intel and not has_market_offers)):
                    low_ref = market_rules._pos_float(prices_info.get("lowest")) if isinstance(prices_info, dict) else None
                    if (
                        low_ref is None
                        or current_price >= int(round(low_ref * qty)) * stale_floor_ratio
                        or not has_cached_intel
                    ):
                        cancel_reason = "stale_no_market_data"

            if not cancel_reason:
                continue

            # V4.0/V4.1 bag-full guard: stale >36h cancels proceed even when bag is full (routes to recoveries/bank);
            # non-stale 24h/72h repricing still honors free_bag reserves.
            is_stale_cancel = cancel_reason.startswith("stale_")
            if non_stale_bag_blocked and not (allow_stale_bag_full and is_stale_cancel):
                continue

            self.scheduler.sleep_human()
            try:
                self.client.market_cancel_listing(char_id, lid)
            except ApiHttpError as exc:
                if self._is_market_too_far_error(exc):
                    if raise_on_too_far:
                        raise
                    self._emit_market_too_far_throttled(char_id, "cancel_listing", error=str(exc))
                    break
                consecutive_failures += 1
                self.logger.emit("market_listing_cancel_failed", level="WARN", char_id=char_id, listing_id=lid, error=str(exc)[:200])
                if consecutive_failures >= 2:
                    break
                continue
            except Exception as exc:
                consecutive_failures += 1
                self.logger.emit("market_listing_cancel_failed", level="WARN", char_id=char_id, listing_id=lid, error=str(exc)[:200])
                if consecutive_failures >= 2:
                    break
                continue
            consecutive_failures = 0
            new_count = prior_count + 1
            meta["reprice_count"] = new_count
            meta_all[lid] = meta
            if item_id:
                item_reprices[item_id] = new_count
            self._invalidate_price_cache(def_id, persist=False)
            self.market_state.update(
                listing_meta=meta_all,
                item_reprice_counts=item_reprices,
                price_cache=dict(self.market_state.data.get("price_cache") or {}),
            )
            canceled_ids.append(lid)
            self._last_canceled_listing_id = lid
            self._last_canceled_listing_ids = list(canceled_ids)
            self._last_canceled_count = len(canceled_ids)
            if free_bag > 0 and def_id not in bag_stackable_defs:
                free_bag = max(0, free_bag - 1)
            self.logger.emit(
                "market_listing_canceled",
                char_id=char_id,
                listing_id=lid,
                def_id=def_id,
                current_price=current_price,
                floor=floor,
                reprice_count=new_count,
                reason=cancel_reason,
                bag_full_bypass=bool(non_stale_bag_blocked and is_stale_cancel),
            )
        return len(canceled_ids) > 0

    def _resolve_catalog_def_id_by_name(self, name: str) -> Optional[str]:
        """Reverse-lookup an item definitionId in catalog by human display name (case-insensitive)."""
        norm = str(name or "").strip().lower()
        if not norm:
            return None
        if self._item_name_to_def_id is None:
            mapping: dict[str, str] = {}
            for def_id, idef in (self.catalog.items or {}).items():
                if not isinstance(idef, dict):
                    continue
                iname = str(idef.get("name") or "").strip().lower()
                if iname and iname not in mapping:
                    mapping[iname] = str(def_id)
            self._item_name_to_def_id = mapping
        return self._item_name_to_def_id.get(norm)

    @staticmethod
    def _parse_market_event_ts(raw_ts: Any, fallback_ts: int) -> tuple[int, str]:
        """Parse server timestamp (ISO or epoch s/ms) into (epoch_s, iso_utc_str)."""
        ts_int: Optional[int] = None
        if isinstance(raw_ts, (int, float)) and not isinstance(raw_ts, bool) and math.isfinite(raw_ts) and raw_ts > 0:
            val = float(raw_ts)
            if val > 1e12:
                val /= 1000.0
            ts_int = int(val)
        elif isinstance(raw_ts, str) and raw_ts.strip():
            s = raw_ts.strip()
            try:
                dt = datetime.datetime.fromisoformat(s.replace("Z", "+00:00"))
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=datetime.timezone.utc)
                ts_int = int(dt.timestamp())
            except Exception:
                try:
                    val = float(s)
                    if math.isfinite(val) and val > 0:
                        if val > 1e12:
                            val /= 1000.0
                        ts_int = int(val)
                except Exception:
                    ts_int = None
        if ts_int is None or ts_int <= 0:
            ts_int = int(fallback_ts)
        iso = datetime.datetime.fromtimestamp(ts_int, tz=datetime.timezone.utc).isoformat()
        return ts_int, iso

    def _build_sold_history_entry(
        self,
        ev: dict[str, Any],
        char: dict[str, Any],
        listing_meta: dict[str, Any],
        now_ts: int,
    ) -> dict[str, Any]:
        """Normalize a SOLD market event into a persistent sales_history entry with listing_meta & catalog fallbacks."""
        def _first_str(*vals: Any) -> Optional[str]:
            for v in vals:
                if isinstance(v, str) and v.strip():
                    return v.strip()
            return None

        def _first_int(*vals: Any) -> Optional[int]:
            for v in vals:
                if v is None or isinstance(v, bool):
                    continue
                try:
                    return int(v)
                except (TypeError, ValueError):
                    try:
                        return int(float(v))
                    except (TypeError, ValueError):
                        continue
            return None

        char_id = _first_str(char.get("id"))
        char_name = _first_str(char.get("name"))
        event_id = _first_str(ev.get("id"))
        item_obj = ev.get("item") if isinstance(ev.get("item"), dict) else {}
        listing_obj = ev.get("listing") if isinstance(ev.get("listing"), dict) else {}
        buyer_obj = ev.get("buyer") if isinstance(ev.get("buyer"), dict) else {}

        listing_id = _first_str(ev.get("listingId"), ev.get("listing_id"), listing_obj.get("id"))
        item_id = _first_str(ev.get("itemId"), ev.get("item_id"), item_obj.get("id"))
        def_id = _first_str(
            ev.get("definitionId"),
            ev.get("defId"),
            ev.get("def_id"),
            item_obj.get("definitionId"),
            item_obj.get("defId"),
            item_obj.get("def_id"),
        )
        raw_name = _first_str(ev.get("name"), ev.get("itemName"), ev.get("item_name"), item_obj.get("name"))
        raw_qty = _first_int(ev.get("quantity"), ev.get("qty"), item_obj.get("quantity"))
        raw_gold = _first_int(
            ev.get("gold"),
            ev.get("totalGold"),
            ev.get("total_gold"),
            ev.get("totalPrice"),
            ev.get("total_price"),
            ev.get("price"),
        )
        buyer = _first_str(
            ev.get("buyerName"),
            ev.get("buyer_name"),
            ev.get("buyer") if isinstance(ev.get("buyer"), str) else None,
            buyer_obj.get("name"),
            buyer_obj.get("username"),
        )

        # Fallback metadata resolution from local listing_meta (by listing_id, then item_id)
        matched_lid: Optional[str] = None
        matched_meta: Optional[dict[str, Any]] = None
        if listing_id and isinstance(listing_meta.get(listing_id), dict):
            matched_lid = listing_id
            matched_meta = listing_meta[listing_id]
        elif item_id:
            best_score = -1
            for lid_k, m_val in listing_meta.items():
                if not isinstance(m_val, dict):
                    continue
                if str(m_val.get("item_id") or "").strip() != item_id:
                    continue
                score = 0
                if char_id and str(m_val.get("char_id") or "") == char_id:
                    score += 4
                if raw_qty is not None and _first_int(m_val.get("qty")) == raw_qty:
                    score += 2
                if raw_gold is not None and _first_int(m_val.get("total_price")) == raw_gold:
                    score += 2
                if score > best_score:
                    best_score = score
                    matched_lid = str(lid_k)
                    matched_meta = m_val

        if matched_meta is not None:
            listing_id = listing_id or matched_lid
            item_id = item_id or _first_str(matched_meta.get("item_id"))
            def_id = def_id or _first_str(matched_meta.get("def_id"))
            if raw_qty is None or raw_qty <= 0:
                meta_qty = _first_int(matched_meta.get("qty"))
                if meta_qty and meta_qty > 0:
                    raw_qty = meta_qty
            if raw_gold is None:
                meta_tp = _first_int(matched_meta.get("total_price"))
                if meta_tp is not None:
                    raw_gold = meta_tp

        # Reverse-lookup def_id from catalog item name when event only gives display name (live /events contract)
        if not def_id and raw_name:
            def_id = self._resolve_catalog_def_id_by_name(raw_name)

        # Unambiguous listing_meta match when listing_id is absent but (char_id, def_id, qty, total_price) uniquely matches
        if not listing_id and def_id and listing_meta:
            exact_matches: list[tuple[str, dict[str, Any]]] = []
            for lid_k, m_val in listing_meta.items():
                if not isinstance(m_val, dict):
                    continue
                if char_id and m_val.get("char_id") and str(m_val.get("char_id")) != char_id:
                    continue
                if str(m_val.get("def_id") or "").strip() != def_id:
                    continue
                if raw_qty is not None and raw_qty > 0 and _first_int(m_val.get("qty")) != raw_qty:
                    continue
                if raw_gold is not None and raw_gold > 0 and _first_int(m_val.get("total_price")) != raw_gold:
                    continue
                exact_matches.append((str(lid_k), m_val))
            if len(exact_matches) == 1:
                lid_u, m_u = exact_matches[0]
                listing_id = lid_u
                item_id = item_id or _first_str(m_u.get("item_id"))
                if raw_qty is None or raw_qty <= 0:
                    mq = _first_int(m_u.get("qty"))
                    if mq and mq > 0:
                        raw_qty = mq

        catalog_name = None
        if def_id and isinstance((self.catalog.items or {}).get(def_id), dict):
            catalog_name = _first_str(self.catalog.items[def_id].get("name"))
        name = raw_name or catalog_name or def_id or "unknown"

        qty = raw_qty if (raw_qty is not None and raw_qty > 0) else 1
        total_gold = max(0, int(raw_gold)) if raw_gold is not None else 0
        unit_price: Optional[int | float] = None
        if qty > 0:
            up = round(float(total_gold) / float(qty), 2)
            unit_price = int(up) if up == int(up) else up

        raw_ts = (
            ev.get("soldAt")
            or ev.get("sold_at")
            or ev.get("createdAt")
            or ev.get("created_at")
            or ev.get("ts")
            or ev.get("timestamp")
        )
        ts_int, time_iso = self._parse_market_event_ts(raw_ts, now_ts)

        return {
            "ts": ts_int,
            "time": time_iso,
            "event_id": event_id,
            "listing_id": listing_id,
            "item_id": item_id,
            "def_id": def_id,
            "name": name,
            "qty": qty,
            "total_gold": total_gold,
            "unit_price": unit_price,
            "buyer": buyer,
            "char_id": char_id,
            "char_name": char_name,
        }

    def _record_and_ack_market_events(
        self,
        char: dict[str, Any],
        evs: list[dict[str, Any]],
        *,
        defer_on_too_far: bool = False,
    ) -> dict[str, Any]:
        """Dedupe, record SOLD/EXPIRED market events into sales_history, and acknowledge via API."""
        eco = self.config.economy
        char_id = str(char.get("id") or "")
        out: dict[str, Any] = {
            "events_acked": 0,
            "sales_gold": 0,
            "expired": 0,
            "sales_recorded": 0,
            "deferred_too_far": False,
        }
        if not evs or not char_id:
            return out

        ids: list[str] = []
        seen_batch_ids: set[str] = set()
        acked_ids_raw = self.market_state.data.get("acked_market_event_ids")
        acked_ids: list[str] = (
            [str(x) for x in acked_ids_raw if str(x or "").strip()]
            if isinstance(acked_ids_raw, list)
            else []
        )
        seen_ids: set[str] = set(acked_ids)
        meta_snapshot = self.market_state.data.get("listing_meta")
        if not isinstance(meta_snapshot, dict):
            meta_snapshot = {}

        sold_gold = 0
        expired = 0
        new_sales: list[dict[str, Any]] = []
        new_seen_ids: list[str] = []
        now_ev_ts = int(time.time())

        for ev in evs:
            if not isinstance(ev, dict):
                continue
            eid = str(ev.get("id") or "").strip()
            already_in_batch = bool(eid and eid in seen_batch_ids)
            if eid and not already_in_batch:
                ids.append(eid)
            already_recorded = bool(eid and (eid in seen_ids or already_in_batch))
            if eid:
                seen_batch_ids.add(eid)
            if already_recorded:
                continue
            if eid:
                new_seen_ids.append(eid)
            status = str(ev.get("status", "")).upper()
            if status == "SOLD":
                sale_entry = self._build_sold_history_entry(ev, char, meta_snapshot, now_ev_ts)
                sold_gold += int(sale_entry.get("total_gold") or 0)
                new_sales.append(sale_entry)
            elif status == "EXPIRED":
                expired += 1

        if not ids:
            return out

        def _persist_sales() -> None:
            if not (new_sales or new_seen_ids):
                return
            max_hist = max(1, int(getattr(eco, "market_sales_history_max", 100) or 100))
            max_acked = max(1, int(getattr(eco, "market_acked_event_ids_max", 500) or 500))
            existing_hist_raw = self.market_state.data.get("sales_history")
            existing_hist: list[dict[str, Any]] = (
                [x for x in existing_hist_raw if isinstance(x, dict)]
                if isinstance(existing_hist_raw, list)
                else []
            )
            ordered_new_sales = [
                pair[1]
                for pair in sorted(
                    enumerate(new_sales),
                    key=lambda p: (int(p[1].get("ts") or 0), p[0]),
                    reverse=True,
                )
            ]
            merged_hist = (ordered_new_sales + existing_hist)[:max_hist]
            merged_acked = (acked_ids + new_seen_ids)[-max_acked:]
            prev_hist_total = int(self.market_state.data.get("sales_history_total") or 0)
            if prev_hist_total < len(existing_hist):
                prev_hist_total = len(existing_hist)
            self.market_state.update(
                sales_total_gold=int(self.market_state.data.get("sales_total_gold") or 0) + sold_gold,
                sales_history=merged_hist,
                sales_history_total=prev_hist_total + len(new_sales),
                acked_market_event_ids=merged_acked,
            )
            for s_ent in new_sales:
                self.logger.emit(
                    "market_listing_sold",
                    event_id=s_ent.get("event_id"),
                    listing_id=s_ent.get("listing_id"),
                    item_id=s_ent.get("item_id"),
                    def_id=s_ent.get("def_id"),
                    name=s_ent.get("name"),
                    qty=s_ent.get("qty"),
                    gold=s_ent.get("total_gold"),
                    unit_price=s_ent.get("unit_price"),
                    buyer=s_ent.get("buyer"),
                    char_id=s_ent.get("char_id"),
                    char_name=s_ent.get("char_name"),
                )

        if defer_on_too_far:
            try:
                self.client.market_ack_events(char_id, ids)
            except ApiHttpError as exc:
                if self._is_market_too_far_error(exc):
                    out["deferred_too_far"] = True
                    return out
                raise
            _persist_sales()
        else:
            # Active char standing at Market: persist sales_history + dedupe IDs right before ack
            # so a mid-ack network failure neither drops the sale nor double-counts on redelivery.
            _persist_sales()
            self.client.market_ack_events(char_id, ids)

        self.logger.emit(
            "market_events_acked",
            char_id=char_id,
            char_name=char.get("name"),
            event_ids=len(ids),
            sold_gold=sold_gold,
            expired=expired,
            new_sales_recorded=len(new_sales),
        )
        out["events_acked"] = len(ids)
        out["sales_gold"] = sold_gold
        out["expired"] = expired
        out["sales_recorded"] = len(new_sales)
        return out

    def _sync_other_chars_market_maintenance(
        self,
        active_char: dict[str, Any],
        *,
        force: bool = False,
    ) -> dict[str, Any]:
        """V3.3: While active_char is standing at Town Hub Market, maintain non-active alts' market state.

        Idempotent, zero auto-buy, zero new fee burn:
        1) Poll & ack SOLD/EXPIRED events for other characters -> record into sales_history.
        2) Check active listings of other characters -> cancel stale zero-volume/overpriced lots per V2 rules
           using active_char's live Market price/definition lookup; prune dead listing_meta entries.
        3) Claim selective reserve-preserving recoveries ONLY when the alt is already near Market;
           otherwise defer cleanly and flag char for Town Hub maintenance on its own session.
        """
        eco = self.config.economy
        summary: dict[str, Any] = {
            "ok": False,
            "checked": 0,
            "events_acked": 0,
            "sales_gold": 0,
            "sales_recorded": 0,
            "canceled": 0,
            "recoveries": 0,
            "deferred": [],
        }
        if not bool(getattr(eco, "enable_market_selling", True)):
            summary["reason"] = "disabled"
            return summary
        now = int(time.time())
        interval_s = max(0, int(getattr(eco, "market_other_chars_sync_interval_s", 600) or 0))
        last_sync = int(self.market_state.data.get("last_other_chars_market_sync_at") or 0)
        if not force and interval_s > 0 and 0 <= (now - last_sync) < interval_s:
            summary["reason"] = "throttled"
            return summary

        active_cid = str(active_char.get("id") or "").strip()
        if not active_cid:
            summary["reason"] = "no_active_char"
            return summary
        hub = str(eco.town_hub_map)
        svc = self.catalog.find_service("dawnglass-market", preferred_maps=[hub])
        m_map = str(svc[0]) if svc else hub
        m_approach = (svc[1].get("approach") or {}) if svc and isinstance(svc[1], dict) else {}

        try:
            all_chars = self.client.list_characters() or []
        except Exception as exc:
            self.logger.emit("other_chars_list_failed", level="WARN", char_id=active_cid, error=str(exc)[:200])
            summary["reason"] = "list_failed"
            return summary

        other_chars = [
            c for c in all_chars
            if isinstance(c, dict) and str(c.get("id") or "").strip() and str(c.get("id")) != active_cid
        ]
        summary["ok"] = True
        if not other_chars:
            self.market_state.update(last_other_chars_market_sync_at=now)
            return summary

        earliest_h = min(
            float(eco.market_reprice_min_age_hours),
            float(getattr(eco, "market_stale_overpriced_cancel_hours", 24.0)),
            float(getattr(eco, "market_stale_illiquid_cancel_hours", 36.0)),
        )

        for other in other_chars:
            other_cid = str(other.get("id") or "").strip()
            other_name = str(other.get("name") or other_cid)
            summary["checked"] += 1
            other_full: Optional[dict[str, Any]] = None
            deferred_this_char = False

            # 1) Events (SOLD / EXPIRED) -> record into sales_history & ack
            try:
                evs = self.client.market_events(other_cid)
                if evs:
                    ev_res = self._record_and_ack_market_events(other, evs, defer_on_too_far=True)
                    if ev_res.get("deferred_too_far"):
                        deferred_this_char = True
                        self._chars_needing_market_hub.add(other_cid)
                        summary["deferred"].append({"char_id": other_cid, "step": "ack_events", "reason": "market_too_far"})
                        self.logger.emit(
                            "alt_market_maintenance_deferred",
                            char_id=other_cid,
                            char_name=other_name,
                            step="ack_events",
                            reason="market_too_far",
                        )
                    else:
                        summary["events_acked"] += int(ev_res.get("events_acked") or 0)
                        summary["sales_gold"] += int(ev_res.get("sales_gold") or 0)
                        summary["sales_recorded"] += int(ev_res.get("sales_recorded") or 0)
            except Exception as exc:
                self.logger.emit(
                    "alt_market_events_failed",
                    level="WARN",
                    char_id=other_cid,
                    char_name=other_name,
                    error=str(exc)[:200],
                )

            # 2) Active listings -> prune dead meta for this char & cancel stale zero-volume/overpriced lots
            try:
                raw_listings = self.client.market_listings(other_cid) or []
                active_listings = [
                    l for l in raw_listings
                    if isinstance(l, dict) and str(l.get("status", "ACTIVE")).upper() == "ACTIVE"
                ]
                active_ids = {str(l.get("id") or "") for l in active_listings if l.get("id")}
                meta_all = dict(self.market_state.data.get("listing_meta") or {})
                pruned_meta = {
                    lid: m for lid, m in meta_all.items()
                    if not (isinstance(m, dict) and str(m.get("char_id") or "") == other_cid)
                    or lid in active_ids
                }
                if pruned_meta != meta_all:
                    self.market_state.update(listing_meta=pruned_meta)
                    meta_all = pruned_meta

                has_aged_listing = False
                for lst in active_listings:
                    lid = str(lst.get("id") or "")
                    m_ent = meta_all.get(lid) if isinstance(meta_all.get(lid), dict) else None
                    listed_at = int((m_ent or {}).get("listed_at") or 0)
                    if listed_at <= 0:
                        raw_created = lst.get("createdAt") or lst.get("created_at")
                        if raw_created:
                            listed_at, _ = self._parse_market_event_ts(raw_created, 0)
                    if listed_at > 0 and ((now - listed_at) / 3600.0) >= earliest_h:
                        has_aged_listing = True
                        break

                if active_listings and has_aged_listing and not deferred_this_char:
                    try:
                        other_full = self._hydrate_char(self.client.get_character(other_cid))
                    except Exception:
                        other_full = None
                    if isinstance(other_full, dict):
                        try:
                            if self._maybe_cancel_overpriced_listing(
                                other_full,
                                other_cid,
                                active_listings,
                                proactive_stale_only=True,
                                price_lookup_char_id=active_cid,
                                raise_on_too_far=True,
                            ):
                                summary["canceled"] += max(1, int(getattr(self, "_last_canceled_count", 1) or 1))
                                canceled_other = set(getattr(self, "_last_canceled_listing_ids", None) or [])
                                if self._last_canceled_listing_id:
                                    canceled_other.add(str(self._last_canceled_listing_id))
                                if canceled_other:
                                    meta_cur_o = dict(self.market_state.data.get("listing_meta") or {})
                                    meta_clean_o = {k: v for k, v in meta_cur_o.items() if k not in canceled_other}
                                    if meta_clean_o != meta_cur_o:
                                        self.market_state.update(listing_meta=meta_clean_o)
                        except ApiHttpError as exc_c:
                            if self._is_market_too_far_error(exc_c):
                                deferred_this_char = True
                                self._chars_needing_market_hub.add(other_cid)
                                summary["deferred"].append({
                                    "char_id": other_cid,
                                    "step": "cancel_listing",
                                    "reason": "market_too_far",
                                })
                                self.logger.emit(
                                    "alt_market_maintenance_deferred",
                                    char_id=other_cid,
                                    char_name=other_name,
                                    step="cancel_listing",
                                    reason="market_too_far",
                                )
                            else:
                                self.logger.emit(
                                    "alt_market_cancel_failed",
                                    level="WARN",
                                    char_id=other_cid,
                                    error=str(exc_c)[:200],
                                )
            except Exception as exc:
                self.logger.emit(
                    "alt_market_listings_failed",
                    level="WARN",
                    char_id=other_cid,
                    char_name=other_name,
                    error=str(exc)[:200],
                )

            # 3) Recoveries -> selective reserve-preserving claim ONLY if alt is near Market; else flag for hub
            try:
                recs = self.client.market_recoveries(other_cid) or []
                if recs:
                    near_mkt = (
                        not deferred_this_char
                        and bool(m_approach)
                        and self._is_near_pos(other, m_map, m_approach, max_dist=1)
                    )
                    if not near_mkt:
                        self._chars_needing_market_hub.add(other_cid)
                        summary["deferred"].append({
                            "char_id": other_cid,
                            "step": "recoveries",
                            "reason": "not_at_market",
                            "count": len(recs),
                        })
                    elif market_rules.has_structured_recovery_items(recs):
                        if other_full is None:
                            other_full = self._hydrate_char(self.client.get_character(other_cid))
                        used_o, cap_o = self._bag_used_and_cap(other_full)
                        plan = market_rules.plan_selective_recoveries(
                            recs,
                            other_full,
                            self.catalog.items,
                            eco,
                            bag_used=used_o,
                            bag_cap=cap_o,
                            bank_qty_by_def=None,  # No bank move on non-active char
                            price_cache=self.market_state.data.get("price_cache"),
                        )
                        claimed_o = 0
                        for rid in list(plan.get("claim_ids") or []):
                            try:
                                self.client.market_claim_recovery(other_cid, rid)
                                claimed_o += 1
                            except ApiHttpError as exc_r:
                                if self._is_bag_full_api_error(exc_r):
                                    break
                                if self._is_market_too_far_error(exc_r):
                                    self._chars_needing_market_hub.add(other_cid)
                                    summary["deferred"].append({
                                        "char_id": other_cid,
                                        "step": "recoveries",
                                        "reason": "market_too_far",
                                    })
                                    break
                                raise
                        if claimed_o > 0:
                            summary["recoveries"] += claimed_o
                            self.logger.emit(
                                "alt_market_recoveries_collected",
                                char_id=other_cid,
                                char_name=other_name,
                                collected=claimed_o,
                                remaining=max(0, len(recs) - claimed_o),
                            )
            except Exception as exc:
                self.logger.emit(
                    "alt_market_recoveries_failed",
                    level="WARN",
                    char_id=other_cid,
                    char_name=other_name,
                    error=str(exc)[:200],
                )

        self.market_state.update(last_other_chars_market_sync_at=now)
        if (
            summary["events_acked"]
            or summary["canceled"]
            or summary["recoveries"]
            or summary["deferred"]
        ):
            self.logger.emit(
                "other_chars_market_maintenance",
                active_char_id=active_cid,
                checked=summary["checked"],
                events_acked=summary["events_acked"],
                sales_gold=summary["sales_gold"],
                sales_recorded=summary["sales_recorded"],
                canceled=summary["canceled"],
                recoveries=summary["recoveries"],
                deferred=len(summary["deferred"]),
            )
        return summary

    def _market_sync_and_sell(self, char: dict[str, Any], primary_element: str) -> dict[str, Any]:
        """Move to dawnglass-market and run events -> deliveries -> listing sync/sell."""
        eco = self.config.economy
        summary: dict[str, Any] = {
            "ok": False, "events_acked": 0, "sales_gold": 0, "expired": 0,
            "recoveries": 0, "listed": [], "skipped": [], "canceled": 0,
        }
        if not bool(eco.enable_market_selling):
            summary["reason"] = "disabled"
            return summary
        char_id = char["id"]
        hub = str(eco.town_hub_map)
        svc = self.catalog.find_service("dawnglass-market", preferred_maps=[hub])
        if not svc:
            self.market_state.update(last_market_sync_at=int(time.time()))
            summary["reason"] = "no_market_service"
            return summary
        m_map, m_service = svc
        if str(char.get("currentMapId") or "") != m_map:
            self.market_state.update(last_market_sync_at=int(time.time()))
            summary["reason"] = "not_in_hub"
            return summary
        mdef_mkt = self.catalog.maps.get(m_map) or {}
        m_approach = m_service.get("approach") or {}
        try:
            self.client.move_to_position(
                char_id,
                m_approach,
                current_pos=char.get("position"),
                map_width=int(mdef_mkt.get("width", 24)),
                map_height=int(mdef_mkt.get("height", 24)),
                blocked_positions=self._map_blocked_positions(str(m_map)),
                blocked_edges=self.catalog.map_blocked_edges(str(m_map)),
            )
            self.scheduler.sleep_human()
            char = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(char)
            # V2.4: If char position was stale and server still reports far from Market, force-move once
            if not self._is_near_pos(char, str(m_map), m_approach, max_dist=1):
                self.client.move_to_position(
                    char_id,
                    m_approach,
                    current_pos=char.get("position"),
                    map_width=int(mdef_mkt.get("width", 24)),
                    map_height=int(mdef_mkt.get("height", 24)),
                    blocked_positions=self._map_blocked_positions(str(m_map)),
                    blocked_edges=self.catalog.map_blocked_edges(str(m_map)),
                    force_move=True,
                )
                self.scheduler.sleep_human()
                char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(char)
        except Exception as exc:
            self.market_state.update(last_market_sync_at=int(time.time()))
            self.logger.emit("market_move_failed", level="WARN", char_id=char_id, error=str(exc)[:200])
            summary["reason"] = "move_failed"
            return summary
        summary["ok"] = True

        # 1) Sales/expiry events -> dedupe, record sales_history, log market_listing_sold, then acknowledge
        try:
            evs = self.client.market_events(char_id)
            if evs:
                ev_res = self._record_and_ack_market_events(char, evs, defer_on_too_far=False)
                if int(ev_res.get("events_acked") or 0) > 0:
                    summary["events_acked"] = int(ev_res["events_acked"])
                    summary["sales_gold"] = int(ev_res["sales_gold"])
                    summary["expired"] = int(ev_res["expired"])
                    summary["sales_recorded"] = int(ev_res["sales_recorded"])
        except Exception as exc:
            self.logger.emit("market_events_failed", level="WARN", char_id=char_id, error=str(exc)[:200])

        # 2) Deliveries (recoveries): selective reserve-preserving claim for structured live recoveries,
        #    falling back to legacy bulk collect when stub entries lack item metadata.
        try:
            recs = self.client.market_recoveries(char_id)
            if recs:
                used, cap = self._bag_used_and_cap(char)
                free_slots = max(0, cap - used)
                if free_slots < 2:
                    char = self._prepare_bag_space_for_recoveries(
                        char,
                        char_id,
                        primary_element,
                        recoveries_count=len(recs),
                        market_map=str(m_map),
                        market_approach=m_approach,
                    )
                    used, cap = self._bag_used_and_cap(char)
                    free_slots = max(0, cap - used)

                if market_rules.has_structured_recovery_items(recs):
                    plan = market_rules.plan_selective_recoveries(
                        recs,
                        char,
                        self.catalog.items,
                        eco,
                        bag_used=used,
                        bag_cap=cap,
                        bank_qty_by_def=self._cached_bank_qty_by_def(),
                        price_cache=self.market_state.data.get("price_cache"),
                    )
                    claim_ids = list(plan.get("claim_ids") or [])
                    bank_merge_defs = set(plan.get("bank_merge_defs") or ())
                    collected = 0
                    hit_bag_full_api = False
                    for rid in claim_ids:
                        try:
                            c_res = self.client.market_claim_recovery(char_id, rid)
                            collected += 1
                            if isinstance(c_res, dict) and ("inventory" in c_res or "character" in c_res):
                                char = self._hydrate_char(
                                    c_res.get("character") if isinstance(c_res.get("character"), dict) else c_res
                                )
                        except ApiHttpError as exc:
                            if self._is_bag_full_api_error(exc):
                                hit_bag_full_api = True
                                break
                            if self._is_market_too_far_error(exc):
                                self._emit_market_too_far_throttled(char_id, "claim_recovery", error=str(exc))
                                break
                            raise
                    if collected > 0:
                        char = self._hydrate_char(self.client.get_character(char_id))
                        self._persist_char_state(char)
                        # Immediately bank-merge claimed Tier-2 stacks (0 net bag & Bank slots!)
                        if bank_merge_defs:
                            char, merged_cnt, moved_b = self._deposit_specific_defs_to_bank(
                                char, char_id, bank_merge_defs, already_at_bank=False
                            )
                            if moved_b:
                                try:
                                    self.client.move_to_position(
                                        char_id,
                                        m_approach,
                                        current_pos=char.get("position"),
                                        map_width=int(mdef_mkt.get("width", 24)),
                                        map_height=int(mdef_mkt.get("height", 24)),
                                        blocked_positions=self._map_blocked_positions(str(m_map)),
                                        blocked_edges=self.catalog.map_blocked_edges(str(m_map)),
                                        force_move=True,
                                    )
                                    self.scheduler.sleep_human()
                                    char = self._hydrate_char(self.client.get_character(char_id))
                                    self._persist_char_state(char)
                                except Exception as exc:
                                    self.logger.emit("market_return_move_failed", level="WARN", char_id=char_id, error=str(exc)[:200])
                        used_after, cap_after = self._bag_used_and_cap(char)
                        remaining = max(0, len(recs) - collected)
                        self._clear_recoveries_skip_warn(char_id)
                        self.logger.emit(
                            "market_recoveries_collected",
                            char_id=char_id,
                            collected=collected,
                            remaining=remaining,
                            bag_used=used_after,
                            bag_cap=cap_after,
                            selective=True,
                            tiers=plan.get("claimed_tiers"),
                        )
                        summary["recoveries"] = collected
                        summary["recoveries_remaining"] = remaining
                        if remaining > 0 and used_after < cap_after:
                            self._emit_recoveries_deferred_info(
                                char_id=char_id,
                                recoveries=remaining,
                                bag_used=used_after,
                                bag_cap=cap_after,
                                reason="bag_reserve_protected",
                            )
                    else:
                        used_after, cap_after = self._bag_used_and_cap(char)
                        if used_after < cap_after and not hit_bag_full_api:
                            self._emit_recoveries_deferred_info(
                                char_id=char_id,
                                recoveries=len(recs),
                                bag_used=used_after,
                                bag_cap=cap_after,
                                reason=str(plan.get("deferred_reason") or "bag_reserve_protected"),
                            )
                        else:
                            self._emit_recoveries_skipped_throttled(
                                char_id=char_id,
                                recoveries=len(recs),
                                bag_used=used_after,
                                bag_cap=cap_after,
                                reason="server_bag_full" if hit_bag_full_api else "bag_full",
                            )
                elif free_slots >= 1:
                    try:
                        res = self.client.market_collect_recoveries(char_id)
                        collected = int(res.get("collected") or 0) if isinstance(res, dict) else 0
                        remaining = int(res.get("remaining") or 0) if isinstance(res, dict) else 0
                        char = self._hydrate_char(self.client.get_character(char_id))
                        self._persist_char_state(char)
                        used_after, cap_after = self._bag_used_and_cap(char)
                        if collected > 0:
                            self._clear_recoveries_skip_warn(char_id)
                            self.logger.emit(
                                "market_recoveries_collected",
                                char_id=char_id,
                                collected=collected,
                                remaining=remaining,
                                bag_used=used_after,
                                bag_cap=cap_after,
                            )
                            summary["recoveries"] = collected
                            summary["recoveries_remaining"] = remaining
                        elif remaining > 0:
                            self._emit_recoveries_skipped_throttled(
                                char_id=char_id,
                                recoveries=remaining,
                                bag_used=used_after,
                                bag_cap=cap_after,
                                reason="server_bag_full_partial",
                            )
                    except ApiHttpError as exc:
                        if self._is_bag_full_api_error(exc):
                            self._emit_recoveries_skipped_throttled(
                                char_id=char_id,
                                recoveries=len(recs),
                                bag_used=used,
                                bag_cap=cap,
                                reason="server_bag_full",
                                error=str(exc)[:200],
                            )
                        else:
                            raise
                else:
                    self._emit_recoveries_skipped_throttled(
                        char_id=char_id,
                        recoveries=len(recs),
                        bag_used=used,
                        bag_cap=cap,
                        reason="bag_full",
                    )
        except Exception as exc:
            self.logger.emit("market_recoveries_failed", level="WARN", char_id=char_id, error=str(exc)[:200])

        # 3) Active listings vs level cap (5 + floor(level / 2)); prune stale listing_meta
        try:
            raw_listings = self.client.market_listings(char_id) or []
        except Exception as exc:
            self.market_state.update(last_market_sync_at=int(time.time()))
            self.logger.emit("market_listings_failed", level="WARN", char_id=char_id, error=str(exc)[:200])
            summary["reason"] = "listings_failed"
            return summary

        active_listings = [
            l for l in raw_listings
            if isinstance(l, dict) and str(l.get("status", "ACTIVE")).upper() == "ACTIVE"
        ]
        active_ids = {str(l.get("id") or "") for l in active_listings if l.get("id")}
        now_prune = int(time.time())
        meta_all = dict(self.market_state.data.get("listing_meta") or {})
        pruned_meta = {
            lid: m for lid, m in meta_all.items()
            if (now_prune - int((m or {}).get("listed_at") or now_prune)) <= 31 * 86400
            and (
                lid in active_ids
                or (
                    isinstance(m, dict)
                    and m.get("char_id")
                    and str(m.get("char_id")) != str(char_id)
                )
            )
        }
        if pruned_meta != meta_all:
            self.market_state.data["listing_meta"] = pruned_meta

        cap_listings = market_rules.max_listings(int(char.get("level") or 1))
        cap_full = cap_listings > 0 and len(active_listings) >= cap_listings
        if active_listings and self._maybe_cancel_overpriced_listing(
            char, char_id, active_listings, proactive_stale_only=(not cap_full)
        ):
            summary["canceled"] = max(1, int(getattr(self, "_last_canceled_count", 1) or 1))
            canceled_lids = set(getattr(self, "_last_canceled_listing_ids", None) or [])
            if self._last_canceled_listing_id:
                canceled_lids.add(str(self._last_canceled_listing_id))
            if canceled_lids:
                meta_cur_m = dict(self.market_state.data.get("listing_meta") or {})
                meta_clean_m = {k: v for k, v in meta_cur_m.items() if k not in canceled_lids}
                if meta_clean_m != meta_cur_m:
                    self.market_state.update(listing_meta=meta_clean_m)
            try:
                char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(char)
            except Exception:
                pass
            # V3.9: If server placed the canceled item in recoveries instead of bag, claim selectively (reserve-safe)
            try:
                post_recs = self.client.market_recoveries(char_id) or []
                if post_recs:
                    used_pr, cap_pr = self._bag_used_and_cap(char)
                    if market_rules.has_structured_recovery_items(post_recs):
                        plan_pr = market_rules.plan_selective_recoveries(
                            post_recs,
                            char,
                            self.catalog.items,
                            eco,
                            bag_used=used_pr,
                            bag_cap=cap_pr,
                            bank_qty_by_def=self._cached_bank_qty_by_def(),
                            price_cache=self.market_state.data.get("price_cache"),
                        )
                        claimed_pr = 0
                        for rid_pr in list(plan_pr.get("claim_ids") or []):
                            try:
                                self.client.market_claim_recovery(char_id, rid_pr)
                                claimed_pr += 1
                            except ApiHttpError as exc_pr:
                                if self._is_bag_full_api_error(exc_pr) or self._is_market_too_far_error(exc_pr):
                                    break
                                raise
                        if claimed_pr > 0:
                            char = self._hydrate_char(self.client.get_character(char_id))
                            self._persist_char_state(char)
                            summary["recoveries"] = int(summary.get("recoveries") or 0) + claimed_pr
                            self.logger.emit(
                                "market_post_cancel_recoveries_collected",
                                char_id=char_id,
                                collected=claimed_pr,
                                remaining=max(0, len(post_recs) - claimed_pr),
                            )
            except Exception as exc_pr:
                self.logger.emit(
                    "market_post_cancel_recoveries_failed",
                    level="WARN",
                    char_id=char_id,
                    error=str(exc_pr)[:200],
                )
            try:
                refreshed_listings = self.client.market_listings(char_id) or []
                active_listings = [
                    l for l in refreshed_listings
                    if isinstance(l, dict) and str(l.get("status", "ACTIVE")).upper() == "ACTIVE"
                ]
            except Exception:
                active_listings = [
                    l for l in active_listings
                    if str(l.get("id") or "") not in canceled_lids
                ]
        slots_free = max(0, cap_listings - len(active_listings))
        if slots_free <= 0:
            self.market_state.update(
                listing_meta=dict(self.market_state.data.get("listing_meta") or {}),
                last_market_sync_at=int(time.time()),
            )
            self.logger.emit("market_listing_cap_full", char_id=char_id, active=len(active_listings), cap=cap_listings)
            return summary

        # Count active listings per definitionId to prevent duplicate stack flooding (e.g. 5x singing_sap)
        active_counts_by_def: dict[str, int] = {}
        meta_cur = dict(self.market_state.data.get("listing_meta") or {})
        for lst in active_listings:
            item_l = lst.get("item") if isinstance(lst.get("item"), dict) else {}
            d_l = str(item_l.get("definitionId") or item_l.get("itemId") or "")
            if not d_l:
                lid_l = str(lst.get("id") or "")
                m_l = meta_cur.get(lid_l) if isinstance(meta_cur.get(lid_l), dict) else {}
                d_l = str(m_l.get("def_id") or "")
            if d_l:
                active_counts_by_def[d_l] = active_counts_by_def.get(d_l, 0) + 1
        max_per_def = max(1, int(getattr(eco, "market_max_active_per_def", 2) or 2))

        # Fee-burn circuit breaker: if cumulative fees exceed realized sales by > deficit cap,
        # require higher liquidity (volume >= 5 + positive week avg) before paying any new fee.
        sales_tot = int(self.market_state.data.get("sales_total_gold") or 0)
        fees_tot = int(self.market_state.data.get("fees_total_gold") or 0)
        fee_deficit_cap = int(getattr(eco, "market_max_net_fee_deficit_gold", 100) or 100)
        fee_circuit_strict = (fees_tot - sales_tot) > fee_deficit_cap
        min_vol_override = max(5, int(getattr(eco, "market_min_volume", 1) or 1)) if fee_circuit_strict else None

        # 4) Build sell candidates: stackable lots + Rare equipment marked keep_sell_market
        reserved = market_rules.active_quest_reserved_defs(
            char.get("questProgress"), self.catalog.quests, self.catalog.recipes
        )
        stack_cands = market_rules.select_stackable_candidates(
            char, self.catalog.items, eco, reserved_defs=reserved
        )
        equip_cands = self._market_equipment_candidates(char, primary_element, reserved)
        candidates = sorted(stack_cands + equip_cands, key=lambda c: (c.min_total, c.quantity), reverse=True)
        max_new = min(int(eco.market_max_listings_per_trip), slots_free)
        gold = int(char.get("gold") or 0)
        level = int(char.get("level") or 1)
        cache_ttl = int(getattr(eco, "market_price_cache_ttl_s", 1800) or 0)
        fresh_sell_ttl = int(getattr(eco, "market_sell_price_fresh_ttl_s", 300) or 0)
        if cache_ttl > 0 and fresh_sell_ttl > 0:
            sell_ttl = min(cache_ttl, fresh_sell_ttl)
        else:
            sell_ttl = cache_ttl
        item_reprices = dict(self.market_state.data.get("item_reprice_counts") or {})
        market_too_far = False
        retried_market_move = False

        for cand in candidates:
            if len(summary["listed"]) >= max_new:
                break
            if market_too_far:
                break
            if active_counts_by_def.get(cand.definition_id, 0) >= max_per_def:
                summary["skipped"].append({"def_id": cand.definition_id, "reason": "per_def_listing_cap"})
                self._emit_market_skip_throttled(
                    char_id, cand.definition_id, cand.quantity, "per_def_listing_cap",
                    active_for_def=active_counts_by_def.get(cand.definition_id, 0),
                    max_per_def=max_per_def,
                )
                continue
            if gold <= 10:
                summary["skipped"].append({"def_id": cand.definition_id, "reason": "insufficient_gold_for_fee"})
                self._emit_market_skip_throttled(
                    char_id, cand.definition_id, cand.quantity, "insufficient_gold_for_fee", gold=gold,
                )
                break
            # Reuse long cache for known no_market_price / illiquid items (avoids pointless API calls),
            # but refresh positive candidates when older than sell_ttl (5m) for accurate listing price.
            cached_long = self._get_cached_market_intel(cand.definition_id, cache_ttl)
            cached = None
            if cached_long is not None:
                c_ent = (self.market_state.data.get("price_cache") or {}).get(cand.definition_id) or {}
                c_quote = c_ent.get("quote") if isinstance(c_ent, dict) else None
                c_reason = str((c_quote or {}).get("reason") or "")
                if isinstance(c_quote, dict) and not c_quote.get("ok") and c_reason in ("no_market_price", "illiquid_zero_volume"):
                    cached = cached_long
                else:
                    cached = self._get_cached_market_intel(cand.definition_id, sell_ttl)
            if cached is not None:
                prices, mresp = cached
                from_cache = True
            else:
                from_cache = False
                try:
                    prices = self.client.market_prices(char_id, cand.definition_id)
                    mresp = self.client.market_definition(char_id, cand.definition_id)
                except ApiHttpError as exc:
                    if self._is_market_too_far_error(exc):
                        if not retried_market_move and str(char.get("currentMapId") or "") == str(m_map):
                            retried_market_move = True
                            try:
                                self.client.move_to_position(
                                    char_id,
                                    m_approach,
                                    current_pos=char.get("position"),
                                    map_width=int(mdef_mkt.get("width", 24)),
                                    map_height=int(mdef_mkt.get("height", 24)),
                                    blocked_positions=self._map_blocked_positions(str(m_map)),
                                    blocked_edges=self.catalog.map_blocked_edges(str(m_map)),
                                    force_move=True,
                                )
                                self.scheduler.sleep_human()
                                char = self._hydrate_char(self.client.get_character(char_id))
                                self._persist_char_state(char)
                                prices = self.client.market_prices(char_id, cand.definition_id)
                                mresp = self.client.market_definition(char_id, cand.definition_id)
                            except ApiHttpError as exc2:
                                if self._is_market_too_far_error(exc2):
                                    market_too_far = True
                                    self._emit_market_too_far_throttled(char_id, "market_definition", error=str(exc2))
                                    break
                                self.logger.emit(
                                    "market_price_fetch_failed", level="WARN",
                                    def_id=cand.definition_id, error=str(exc2)[:200],
                                )
                                continue
                            except Exception as exc2:
                                self.logger.emit(
                                    "market_price_fetch_failed", level="WARN",
                                    def_id=cand.definition_id, error=str(exc2)[:200],
                                )
                                continue
                        else:
                            market_too_far = True
                            self._emit_market_too_far_throttled(char_id, "market_definition", error=str(exc))
                            break
                    else:
                        self.logger.emit(
                            "market_price_fetch_failed", level="WARN",
                            def_id=cand.definition_id, error=str(exc)[:200],
                        )
                        continue
                except Exception as exc:
                    self.logger.emit(
                        "market_price_fetch_failed", level="WARN",
                        def_id=cand.definition_id, error=str(exc)[:200],
                    )
                    continue
            item_def = self.catalog.items.get(cand.definition_id) or {}
            item_obj = self._find_inventory_item(char, cand.item_id) or {}
            if cand.category == "equipment":
                quote = market_rules.price_equipment(
                    item_obj, mresp, prices, cand.min_total, eco,
                    strict_require_week=fee_circuit_strict,
                )
            else:
                unit_min = market_rules.unit_min_price(cand.definition_id, item_def, level)
                quote = market_rules.price_stackable(
                    cand.definition_id, cand.quantity, mresp, prices, unit_min, eco,
                    min_volume_override=min_vol_override,
                    strict_require_week=fee_circuit_strict,
                )
            if not from_cache:
                self._store_price_snapshot(cand.definition_id, prices, quote, market_resp=mresp, persist=False)
            if not quote.ok:
                summary["skipped"].append({"def_id": cand.definition_id, "reason": quote.reason})
                self._emit_market_skip_throttled(
                    char_id, cand.definition_id, cand.quantity, quote.reason,
                    min_total=quote.min_total, floor_total=quote.floor_total, volume=quote.volume,
                )
                continue
            if quote.fee > (gold - 10):
                summary["skipped"].append({"def_id": cand.definition_id, "reason": "insufficient_gold_for_fee"})
                self._emit_market_skip_throttled(
                    char_id, cand.definition_id, cand.quantity, "insufficient_gold_for_fee",
                    fee=quote.fee, gold=gold,
                )
                continue
            self.scheduler.sleep_human()
            try:
                res = self.client.market_create_listing(char_id, cand.item_id, cand.quantity, quote.target_total)
                listing_id = None
                if isinstance(res, dict):
                    listing_id = res.get("id") or (res.get("listing") or {}).get("id")
                gold -= quote.fee
                active_counts_by_def[cand.definition_id] = active_counts_by_def.get(cand.definition_id, 0) + 1
                meta_all = dict(self.market_state.data.get("listing_meta") or {})
                if listing_id:
                    meta_entry: dict[str, Any] = {
                        "char_id": str(char_id),
                        "def_id": cand.definition_id,
                        "item_id": cand.item_id,
                        "qty": cand.quantity,
                        "total_price": quote.target_total,
                        "expected_net": quote.expected_net,
                        "listed_at": int(time.time()),
                        "reprice_count": int(item_reprices.get(cand.item_id, 0)),
                    }
                    if cand.category == "equipment":
                        meta_entry["card_slots"] = int(item_obj.get("cardSlots") or 0)
                    meta_all[str(listing_id)] = meta_entry
                self._invalidate_price_cache(cand.definition_id, persist=False)
                self.market_state.update(
                    listing_meta=meta_all,
                    price_cache=dict(self.market_state.data.get("price_cache") or {}),
                    fees_total_gold=int(self.market_state.data.get("fees_total_gold") or 0) + quote.fee,
                    expected_sales_gold=int(self.market_state.data.get("expected_sales_gold") or 0) + int(quote.expected_net),
                )
                entry = {
                    "listing_id": listing_id,
                    "def_id": cand.definition_id,
                    "item_id": cand.item_id,
                    "qty": cand.quantity,
                    "total_price": quote.target_total,
                    "fee": quote.fee,
                    "expected_net": quote.expected_net,
                    "floor": quote.floor_total,
                    "volume": quote.volume,
                }
                summary["listed"].append(entry)
                self.logger.emit(
                    "market_listing_created",
                    listing_id=listing_id,
                    def_id=cand.definition_id,
                    qty=cand.quantity,
                    total_price=quote.target_total,
                    fee=quote.fee,
                    expected_net=quote.expected_net,
                    floor_total=quote.floor_total,
                    step=quote.step,
                    fee_ratio=round(quote.fee_ratio, 4),
                    volume=quote.volume,
                    week_unit=quote.week_unit,
                )
            except Exception as exc:
                self.logger.emit(
                    "market_listing_failed", level="WARN",
                    def_id=cand.definition_id, item_id=cand.item_id,
                    qty=cand.quantity, total_price=quote.target_total, error=str(exc)[:240],
                )

        # 5) Snapshot sales report (read-only) then flush state & refresh char
        if not market_too_far:
            try:
                report = self.client.market_report(char_id, page=0)
                if isinstance(report, dict):
                    self.logger.emit(
                        "market_report_snapshot",
                        today=report.get("today"), week=report.get("week"),
                        month=report.get("month"), count=report.get("count"),
                    )
            except ApiHttpError as exc:
                if self._is_market_too_far_error(exc):
                    self._emit_market_too_far_throttled(char_id, "market_report", error=str(exc))
                else:
                    self.logger.emit("market_report_failed", level="WARN", char_id=char_id, error=str(exc)[:200])
            except Exception as exc:
                self.logger.emit("market_report_failed", level="WARN", char_id=char_id, error=str(exc)[:200])

        self.market_state.update(
            price_cache=dict(self.market_state.data.get("price_cache") or {}),
            listing_meta=dict(self.market_state.data.get("listing_meta") or {}),
            last_market_sync_at=int(time.time()),
        )
        char_after = self._hydrate_char(self.client.get_character(char_id))
        self._persist_char_state(char_after)
        return summary

    # --- Phase 1D: Craft arbitrage engine -------------------------------------

    def _price_cached(
        self, char_id: str, def_id: str, *, persist: bool = True
    ) -> Optional[dict[str, Any]]:
        """Return prices for def_id, reusing market_state price_cache for TTL."""
        now = int(time.time())
        ttl = int(self.config.economy.market_price_cache_ttl_s)
        cache = dict(self.market_state.data.get("price_cache") or {})
        ent = cache.get(def_id)
        if isinstance(ent, dict) and ent.get("fetched_at"):
            age = now - int(ent.get("fetched_at") or 0)
            if 0 <= age <= ttl and "lowest" in ent and "week" in ent and "volume" in ent:
                return {
                    "lowest": ent.get("lowest"),
                    "week": ent.get("week"),
                    "month": ent.get("month"),
                    "volume": ent.get("volume", 0),
                }
        try:
            p = self.client.market_prices(char_id, def_id)
        except ApiHttpError as exc:
            if self._is_market_too_far_error(exc):
                self._emit_market_too_far_throttled(char_id, f"prices:{def_id}", error=str(exc))
                if isinstance(ent, dict) and "lowest" in ent and "week" in ent and "volume" in ent:
                    return {
                        "lowest": ent.get("lowest"),
                        "week": ent.get("week"),
                        "month": ent.get("month"),
                        "volume": ent.get("volume", 0),
                    }
                return None
            self.logger.emit("market_price_fetch_failed", level="WARN", def_id=def_id, error=str(exc)[:200])
            return None
        except Exception as exc:
            self.logger.emit("market_price_fetch_failed", level="WARN", def_id=def_id, error=str(exc)[:200])
            return None
        if not isinstance(p, dict):
            return None
        prices_norm = {
            "lowest": p.get("lowest"),
            "week": p.get("week"),
            "month": p.get("month"),
            "volume": p.get("volume", 0),
        }
        cache[def_id] = {
            "fetched_at": now,
            **prices_norm,
            "prices": dict(prices_norm),
            "quote": (ent or {}).get("quote") if isinstance(ent, dict) else None,
        }
        self.market_state.data["price_cache"] = cache
        if persist:
            self.market_state.update(price_cache=cache)
        return p

    def _craft_arbitrage_at_hub(
        self, char: dict[str, Any], primary_element: str
    ) -> dict[str, Any]:
        """Evaluate & execute profitable recipes (and basic self-supply meals) at LW-H0."""
        eco = self.config.economy
        summary: dict[str, Any] = {
            "executed": 0, "net_profit": 0, "executed_recipes": [], "skipped": [], "moved": False,
        }
        if not bool(eco.enable_craft_arbitrage):
            summary["reason"] = "disabled"
            return summary
        hub = str(eco.town_hub_map)
        char_id = char["id"]
        if str(char.get("currentMapId") or "") != hub:
            summary["reason"] = "not_in_hub"
            return summary
        now = int(time.time())
        skip_map = dict(self.market_state.data.get("craft_skip_until") or {})
        # Active listings by result definition (to enforce stock caps; fallback to local listing_meta on API error)
        listings_by_def: dict[str, int] = {}
        try:
            for lst in (self.client.market_listings(char_id) or []):
                if not isinstance(lst, dict):
                    continue
                if str(lst.get("status", "ACTIVE")).upper() != "ACTIVE":
                    continue
                item = lst.get("item") if isinstance(lst.get("item"), dict) else {}
                did = str(item.get("definitionId") or item.get("itemId") or "")
                if did:
                    listings_by_def[did] = listings_by_def.get(did, 0) + int(lst.get("quantity") or 0)
        except Exception as exc:
            self.logger.emit("craft_listings_fetch_failed", level="WARN", char_id=char_id, error=str(exc)[:200])
            for meta in (self.market_state.data.get("listing_meta") or {}).values():
                if not isinstance(meta, dict):
                    continue
                did = str(meta.get("def_id") or "")
                if did:
                    listings_by_def[did] = listings_by_def.get(did, 0) + int(meta.get("qty") or 0)

        def inv_counts_of(c: dict[str, Any]) -> dict[str, int]:
            counts: dict[str, int] = {}
            for item in c.get("inventory") or []:
                if not isinstance(item, dict) or item.get("equipped"):
                    continue
                did = str(item.get("definitionId") or item.get("itemId") or "")
                if not did:
                    continue
                q = item.get("quantity")
                counts[did] = counts.get(did, 0) + int(q if q is not None else 1)
            return counts

        # Protect active quest ingredients from being consumed by arbitrage/self-supply
        reserved_defs = market_rules.active_quest_reserved_defs(
            char.get("questProgress"), self.catalog.quests, self.catalog.recipes
        )

        # Bounded price fetcher with in-memory memoization & single batched disk flush
        max_fetches = max(1, int(getattr(eco, "craft_max_price_fetches_per_trip", 20)))
        ttl = int(eco.market_price_cache_ttl_s)
        fetch_state: dict[str, Any] = {"fetches": 0, "dirty": False, "failed": set(), "budget_logged": False}

        def _is_cache_fresh(did: str) -> bool:
            ent = (self.market_state.data.get("price_cache") or {}).get(did)
            if not isinstance(ent, dict) or not ent.get("fetched_at"):
                return False
            age = int(time.time()) - int(ent.get("fetched_at") or 0)
            return 0 <= age <= ttl and "lowest" in ent and "week" in ent and "volume" in ent

        def _get_prices(did: str) -> Optional[dict[str, Any]]:
            if did in fetch_state["failed"]:
                return None
            if _is_cache_fresh(did):
                return self._price_cached(char_id, did, persist=False)
            if fetch_state["fetches"] >= max_fetches:
                if not fetch_state["budget_logged"]:
                    fetch_state["budget_logged"] = True
                    self.logger.emit(
                        "craft_price_fetch_budget_reached", level="WARN",
                        char_id=char_id, max_fetches=max_fetches,
                    )
                return None
            fetch_state["fetches"] += 1
            res = self._price_cached(char_id, did, persist=False)
            if res is None:
                fetch_state["failed"].add(did)
            else:
                fetch_state["dirty"] = True
            return res

        try:
            inv_counts = inv_counts_of(char)
            level = int(char.get("level") or 1)
            init_bag_used, init_bag_cap = self._bag_used_and_cap(char)
            arb_min_free = max(0, int(getattr(eco, "craft_arbitrage_min_free_bag_after", 1)))
            candidates: list[dict[str, Any]] = []
            self_supply_rids: set[str] = set()

            # Step 1: self-supply basic meals (respect skip backoff & active quest ingredients)
            for rid in ("silverfin_chowder", "silverfin_broth"):
                if now < int(skip_map.get(rid) or 0):
                    continue
                recipe = self.catalog.recipes.get(rid)
                if not recipe:
                    continue
                sup = craft_rules.evaluate_self_supply(
                    recipe, char, inv_counts, self.catalog, eco,
                    reserved_defs=reserved_defs,
                    bag_used=init_bag_used,
                    bag_cap=init_bag_cap,
                )
                if sup:
                    ok_bag, bag_reason = craft_rules.has_bag_space_for_craft(
                        recipe,
                        char.get("inventory") or [],
                        int(sup.get("quantity") or 1),
                        init_bag_used,
                        init_bag_cap,
                        catalog_items=self.catalog.items,
                        min_free_after=0,
                    )
                    if not ok_bag:
                        summary["skipped"].append({"recipe_id": rid, "reason": bag_reason})
                        self._emit_craft_bag_full_throttled(char_id, rid, bag_reason, init_bag_used, init_bag_cap)
                        continue
                    candidates.append(sup)
                    self_supply_rids.add(rid)

            # Step 2: profit arbitrage on craftable consumables/keys/resources
            for rid, recipe in self.catalog.recipes.items():
                if rid in self_supply_rids:
                    continue
                if now < int(skip_map.get(rid) or 0):
                    continue
                out_id = str(recipe.get("resultItemId") or "")
                out_def = self.catalog.items.get(out_id) or {}
                out_type = str(out_def.get("type") or "").lower()
                if out_type not in ("consumable", "key", "resource") and not market_rules.is_key_item(out_id, out_def):
                    continue
                prof = str(recipe.get("professionId") or "")
                if self.catalog.profession_level(char, prof) < int(recipe.get("requiredLevel") or 1):
                    continue
                ingredients = recipe.get("ingredients") or []
                if not ingredients:
                    continue
                if reserved_defs and any(str(ing.get("itemId") or "") in reserved_defs for ing in ingredients):
                    continue
                # Fast ingredient pre-filter before any price request
                max_craftable = None
                for ing in ingredients:
                    iid = str(ing.get("itemId") or "")
                    q = max(1, int(ing.get("quantity") or 1))
                    n = int(inv_counts.get(iid, 0)) // q
                    max_craftable = n if max_craftable is None else min(max_craftable, n)
                if not max_craftable or max_craftable <= 0:
                    continue
                # V2.4: Fast bag-space precheck BEFORE any price fetch or workshop walk (stops 422 INVENTORY_FULL!)
                ok_bag_pre, bag_reason_pre = craft_rules.has_bag_space_for_craft(
                    recipe,
                    char.get("inventory") or [],
                    1,
                    init_bag_used,
                    init_bag_cap,
                    catalog_items=self.catalog.items,
                    min_free_after=arb_min_free,
                )
                if not ok_bag_pre:
                    summary["skipped"].append({"recipe_id": rid, "reason": bag_reason_pre})
                    self._emit_craft_bag_full_throttled(char_id, rid, bag_reason_pre, init_bag_used, init_bag_cap)
                    continue
                cand = craft_rules.evaluate_arbitrage(
                    recipe, char, inv_counts, listings_by_def, self.catalog, self.strategy,
                    eco, _get_prices, level=level, reserved_defs=reserved_defs,
                )
                if cand:
                    candidates.append(cand)

            # Self-supply first, then highest net profit
            candidates.sort(key=lambda c: (1 if c.get("self_supply") else 0, int(c.get("net_profit") or 0)), reverse=True)
            max_exec = int(eco.craft_max_recipes_per_town_trip)
            stock_caps = getattr(eco, "craft_max_inventory_stock", {}) or {}
            for cand in candidates:
                if int(summary["executed"]) >= max_exec:
                    break
                rid = str(cand["recipe_id"])
                if now < int(skip_map.get(rid) or 0):
                    summary["skipped"].append({"recipe_id": rid, "reason": "skip_backoff"})
                    continue
                # Refresh character BEFORE gold fee, ingredient, and stock cap checks
                cur_char = self._hydrate_char(self.client.get_character(char_id))
                gold = int(cur_char.get("gold") or 0)
                fee = int(cand.get("craft_fee") or 0)
                if fee > 0:
                    allowed, why = craft_rules.can_pay_craft_fee(
                        gold, fee, self._craft_session_gold_spent, eco
                    )
                    if not allowed:
                        summary["skipped"].append({"recipe_id": rid, "reason": why})
                        continue
                # Re-verify ingredients/qty & stock/stack caps after previous crafts in this same routine
                cur_inv = inv_counts_of(cur_char)
                recipe = self.catalog.recipes.get(rid) or {}
                if craft_rules.silverfin_protected_for_chowder(recipe, cur_inv, eco):
                    summary["skipped"].append({"recipe_id": rid, "reason": "silverfin_reserved_for_chowder"})
                    continue
                qty = int(cand.get("quantity") or 1)
                result_qty = max(1, int(recipe.get("resultQuantity") or 1))
                out_id = str(cand.get("result_item_id") or recipe.get("resultItemId") or "")
                max_after = None
                for ing in recipe.get("ingredients") or []:
                    iid = str(ing.get("itemId") or "")
                    q = max(1, int(ing.get("quantity") or 1))
                    n = int(cur_inv.get(iid, 0)) // q
                    max_after = n if max_after is None else min(max_after, n)
                if not max_after or max_after < qty:
                    summary["skipped"].append({"recipe_id": rid, "reason": "ingredients_after_refresh"})
                    continue
                cur_existing = int(cur_inv.get(out_id, 0)) + int(listings_by_def.get(out_id, 0))
                if cur_existing + qty * result_qty > 999:
                    summary["skipped"].append({"recipe_id": rid, "reason": "stack_cap_after_refresh"})
                    continue
                if not cand.get("self_supply") and out_id in stock_caps:
                    cap = int(stock_caps[out_id])
                    if cur_existing >= cap or cur_existing + qty * result_qty > cap:
                        summary["skipped"].append({"recipe_id": rid, "reason": "stock_cap_after_refresh"})
                        continue
                # V2.4: Re-verify backpack slot space after refresh (before walking to workshop or calling API!)
                cur_bag_used, cur_bag_cap = self._bag_used_and_cap(cur_char)
                ok_bag_now, bag_reason_now = craft_rules.has_bag_space_for_craft(
                    recipe,
                    cur_char.get("inventory") or [],
                    qty,
                    cur_bag_used,
                    cur_bag_cap,
                    catalog_items=self.catalog.items,
                    min_free_after=0 if cand.get("self_supply") else arb_min_free,
                )
                if not ok_bag_now:
                    summary["skipped"].append({"recipe_id": rid, "reason": bag_reason_now})
                    self._emit_craft_bag_full_throttled(char_id, rid, bag_reason_now, cur_bag_used, cur_bag_cap)
                    continue
                prof = str(cand.get("profession_id") or recipe.get("professionId") or "")
                ws = self.catalog.workshop_for_profession(prof)
                if not ws:
                    summary["skipped"].append({"recipe_id": rid, "reason": "no_workshop"})
                    continue
                ws_map, ws_def = ws
                ws_id = str(ws_def.get("id") or cand.get("workshop_id") or f"{prof}-workshop")
                try:
                    if str(cur_char.get("currentMapId") or "") != str(ws_map):
                        summary["moved"] = True
                        self.client.travel_to_map(
                            char_id, str(cur_char.get("currentMapId") or ""), str(ws_map),
                            self.catalog, current_pos=cur_char.get("position"),
                            on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
                        )
                        cur_char = self._hydrate_char(self.client.get_character(char_id))
                    mdef_ws = self.catalog.maps.get(str(ws_map)) or {}
                    summary["moved"] = True
                    self.client.move_to_position(
                        char_id, ws_def.get("approach") or {},
                        current_pos=cur_char.get("position"),
                        map_width=int(mdef_ws.get("width", 24)),
                        map_height=int(mdef_ws.get("height", 24)),
                        blocked_positions=self._map_blocked_positions(str(ws_map)),
                        blocked_edges=self.catalog.map_blocked_edges(str(ws_map)),
                    )
                except Exception as exc:
                    self.logger.emit("craft_move_failed", level="WARN", char_id=char_id, recipe_id=rid, error=str(exc)[:200])
                    summary["skipped"].append({"recipe_id": rid, "reason": "move_failed"})
                    continue
                self.scheduler.sleep_human()
                res = None
                try:
                    res = self.client.craft_recipe(char_id, rid, ws_id, quantity=qty)
                except ApiHttpError as exc:
                    code_up = str(exc.code or "").upper()
                    body_up = (exc.body or "").upper()
                    if exc.status == 422 and (code_up == "WORKSHOP_REQUIRED" or "WORKSHOP_REQUIRED" in body_up):
                        indoor = self.catalog.find_workshop(prof, prefer_outdoor=False)
                        if indoor and indoor[0] and indoor[1] and str(indoor[0]) != str(ws_map):
                            indoor_ws_id = str(indoor[1].get("id") or ws_id)
                            try:
                                summary["moved"] = True
                                self.client.travel_to_map(
                                    char_id, str(cur_char.get("currentMapId") or ws_map), str(indoor[0]), self.catalog,
                                    current_pos=cur_char.get("position"),
                                    on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
                                )
                                cur_char = self._hydrate_char(self.client.get_character(char_id))
                                imap = self.catalog.maps.get(str(indoor[0])) or {}
                                self.client.move_to_position(
                                    char_id, indoor[1].get("approach") or {},
                                    current_pos=cur_char.get("position"),
                                    map_width=int(imap.get("width", 24)), map_height=int(imap.get("height", 24)),
                                    blocked_positions=self._map_blocked_positions(str(indoor[0])),
                                    blocked_edges=self.catalog.map_blocked_edges(str(indoor[0])),
                                )
                                self.scheduler.sleep_human()
                                res = self.client.craft_recipe(char_id, rid, indoor_ws_id, quantity=qty)
                            except Exception as exc2:
                                skip_map[rid] = now + int(eco.craft_skip_backoff_s)
                                self.market_state.update(craft_skip_until=skip_map)
                                self.logger.emit("craft_arbitrage_failed", level="WARN", char_id=char_id,
                                                 recipe_id=rid, error=str(exc2)[:220])
                                summary["skipped"].append({"recipe_id": rid, "reason": "workshop_fallback_failed"})
                                continue
                        else:
                            skip_map[rid] = now + int(eco.craft_skip_backoff_s)
                            self.market_state.update(craft_skip_until=skip_map)
                            self.logger.emit("craft_arbitrage_failed", level="WARN", char_id=char_id,
                                             recipe_id=rid, error=str(exc)[:220])
                            summary["skipped"].append({"recipe_id": rid, "reason": "workshop_required_no_indoor"})
                            continue
                    else:
                        if exc.status == 422 or code_up in ("INSUFFICIENT_GOLD", "INSUFFICIENT_INGREDIENTS", "STACK_LIMIT", "INSUFFICIENT_MATERIALS"):
                            skip_map[rid] = now + int(eco.craft_skip_backoff_s)
                            self.market_state.update(craft_skip_until=skip_map)
                        if self._is_bag_full_api_error(exc):
                            cb_used, cb_cap = self._bag_used_and_cap(cur_char)
                            self._emit_craft_bag_full_throttled(char_id, rid, "server_inventory_full", cb_used, cb_cap)
                            summary["skipped"].append({"recipe_id": rid, "reason": "server_inventory_full"})
                        else:
                            self.logger.emit("craft_arbitrage_failed", level="WARN", char_id=char_id,
                                             recipe_id=rid, status=exc.status, error_code=exc.code, error=str(exc)[:220])
                            summary["skipped"].append({"recipe_id": rid, "reason": f"api_{exc.status}"})
                        continue
                except Exception as exc:
                    self.logger.emit("craft_arbitrage_failed", level="WARN", char_id=char_id,
                                     recipe_id=rid, error=str(exc)[:220])
                    summary["skipped"].append({"recipe_id": rid, "reason": "exception"})
                    continue
                # Success: refresh char, update counters/state, log profit
                cur_char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(cur_char)
                self._craft_session_gold_spent += fee
                summary["executed"] = int(summary["executed"]) + 1
                summary["net_profit"] = int(summary["net_profit"]) + int(cand.get("net_profit") or 0)
                summary["executed_recipes"].append({
                    "recipe_id": rid, "quantity": qty,
                    "expected_sell": int(cand.get("expected_sell") or 0),
                    "material_cost": int(cand.get("material_cost") or 0),
                    "craft_fee": fee, "net_profit": int(cand.get("net_profit") or 0),
                    "margin": float(cand.get("margin") or 0.0),
                    "self_supply": bool(cand.get("self_supply")),
                })
                upd: dict[str, Any] = {
                    "craft_session_gold_spent": self._craft_session_gold_spent,
                    "crafts_total_gold_fee_spent": int(self.market_state.data.get("crafts_total_gold_fee_spent", 0)) + fee,
                    "crafts_completed_count": int(self.market_state.data.get("crafts_completed_count", 0)) + 1,
                    "crafts_estimated_profit_gold": int(self.market_state.data.get("crafts_estimated_profit_gold", 0)) + max(0, int(cand.get("net_profit") or 0)),
                }
                if fetch_state["dirty"]:
                    upd["price_cache"] = dict(self.market_state.data.get("price_cache") or {})
                    fetch_state["dirty"] = False
                self.market_state.update(**upd)
                self.logger.emit(
                    "craft_arbitrage_done",
                    char_id=char_id,
                    recipe_id=rid,
                    quantity=qty,
                    expected_sell=int(cand.get("expected_sell") or 0),
                    material_cost=int(cand.get("material_cost") or 0),
                    craft_fee=fee,
                    net_profit=int(cand.get("net_profit") or 0),
                    margin=round(float(cand.get("margin") or 0.0), 4),
                    self_supply=bool(cand.get("self_supply")),
                    result=str(res.get("result", ""))[:100] if isinstance(res, dict) else "",
                )
            return summary
        finally:
            if fetch_state["dirty"]:
                self.market_state.update(price_cache=dict(self.market_state.data.get("price_cache") or {}))

    def _optimize_inventory_and_gold(self, char: dict[str, Any], primary_element: str) -> None:
        char_id = char["id"]
        level = int(char.get("level", 1))
        inv = char.get("inventory") or []
        dust = self._inv_dust(char)

        # Build current equipped score map by slot (with catalog + affix support & dungeon HP boost)
        vit_w = self._dungeon_vitality_weight(char)
        equipped_scores = self._equipped_slot_scores(inv, primary_element, vitality_weight=vit_w)

        # Immediate stat upgrades only (dismantling is exclusively handled at the Smithy batch)
        equipped_any = False
        for item in inv:
            def_id = str(item.get("definitionId") or item.get("itemId") or "")
            item_def = self.catalog.items.get(def_id) or {}
            is_equip = bool(item.get("slot") or item_def.get("slot")) or item.get("kind") == "equipment" or item_def.get("type") == "equipment"
            if not is_equip or item.get("equipped"):
                continue
            inst_id = str(item.get("id") or "").strip()
            if not inst_id:
                continue
            slot = str(item.get("slot") or item_def.get("slot") or "")
            cur_slot_score = equipped_scores.get(slot, float(item.get("equippedSlotScore", 0.0)))
            dec = self.strategy.evaluate_equipment(
                item=item,
                primary_element=primary_element,
                current_equipped_score=cur_slot_score,
                current_dust=dust,
                player_level=level,
                vitality_weight=vit_w,
            )
            if dec.action == "keep_equip" and dec.item_id == inst_id:
                self.scheduler.sleep_human()
                try:
                    self.client.equip_item(char_id, inst_id)
                    equipped_any = True
                    if slot:
                        equipped_scores[slot] = dec.score
                    self.logger.emit("equipment_equipped", item_id=inst_id, slot=slot, reason=dec.reason)
                except Exception as exc:
                    self.logger.emit("equipment_equip_failed", level="WARN", item_id=inst_id, error=str(exc))

        if equipped_any:
            try:
                char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(char)
            except Exception:
                pass

        # Opportunistic in-place dismantle only if already standing at a Smithy
        if self._is_at_smithy(char):
            now = int(time.time())
            if now >= int(self.state.data.get("smithy_cooldown_until") or 0):
                cands = self._pending_dismantle(char, primary_element)
                if cands:
                    res = self._dismantle_batch_at_smithy(char, cands)
                    if res.get("done"):
                        try:
                            char = self._hydrate_char(self.client.get_character(char_id))
                            self._persist_char_state(char)
                        except Exception:
                            pass

    @staticmethod
    def _is_too_far_error(exc: ApiHttpError) -> bool:
        if exc.status != 422:
            return False
        code = (exc.code or "").upper()
        body = (exc.body or "").upper()
        return code == "TOO_FAR" or "TOO_FAR" in body or "MOVE CLOSER" in body

    @staticmethod
    def _is_encounter_required_error(exc: ApiHttpError) -> bool:
        if exc.status != 422:
            return False
        code = (exc.code or "").upper()
        body = (exc.body or "").upper()
        return (
            code == "ENCOUNTER_REQUIRED"
            or "ENCOUNTER_REQUIRED" in body
            or "APPROACH A CREATURE GROUP FIRST" in body
        )

    @staticmethod
    def _is_colyseus_too_far_error(exc: ColyseusCommandError) -> bool:
        code = str(getattr(exc, "code", "") or "").upper()
        msg = str(exc).upper()
        return code == "TOO_FAR" or "TOO_FAR" in msg or "MOVE CLOSER" in msg or "TOO FAR" in msg

    @staticmethod
    def _manhattan_dist(pos_a: Optional[dict[str, Any]], pos_b: Optional[dict[str, Any]]) -> Optional[int]:
        if not (isinstance(pos_a, dict) and isinstance(pos_b, dict)):
            return None
        if "x" not in pos_a or "y" not in pos_a or "x" not in pos_b or "y" not in pos_b:
            return None
        return abs(int(pos_a["x"]) - int(pos_b["x"])) + abs(int(pos_a["y"]) - int(pos_b["y"]))

    @staticmethod
    def _resource_blocked_positions(
        mdef: dict[str, Any],
        adventure_entities: Optional[list[dict[str, Any]]] = None,
    ) -> set[tuple[int, int]]:
        blocked: set[tuple[int, int]] = set()
        for r in mdef.get("resources") or []:
            pos = r.get("position")
            if isinstance(pos, dict) and "x" in pos and "y" in pos:
                blocked.add((int(pos["x"]), int(pos["y"])))
        for ent in adventure_entities or []:
            if ent.get("kind") == "resource" and "x" in ent and "y" in ent:
                blocked.add((int(ent["x"]), int(ent["y"])))
        return blocked

    def _map_blocked_positions(
        self,
        map_id: str,
        adventure_entities: Optional[list[dict[str, Any]]] = None,
        *,
        include_resources: bool = True,
        include_npcs: bool = False,
        extra_blocked: Optional[set[tuple[int, int]]] = None,
    ) -> set[tuple[int, int]]:
        """Combine static map terrain/structure obstacles with live resources/NPCs."""
        blocked = self.catalog.map_blocked_cells(
            map_id,
            include_resources=include_resources,
            include_npcs=include_npcs,
            extra_blocked=extra_blocked,
        )
        for ent in adventure_entities or []:
            if "x" not in ent or "y" not in ent:
                continue
            ekind = str(ent.get("kind") or "")
            if include_resources and ekind == "resource":
                blocked.add((int(ent["x"]), int(ent["y"])))
            elif include_npcs and ekind == "npc":
                blocked.add((int(ent["x"]), int(ent["y"])))
        return blocked

    @staticmethod
    def _resolve_live_entity_pos(
        entity_id: str,
        fallback_pos: Optional[dict[str, Any]],
        world: Optional[dict[str, Any]],
    ) -> Optional[dict[str, int]]:
        """Prefer live entity position from world snapshot `adventureEntities` over static catalog."""
        if isinstance(world, dict):
            for ent in world.get("adventureEntities") or []:
                if str(ent.get("id") or "") == str(entity_id) and "x" in ent and "y" in ent:
                    return {"x": int(ent["x"]), "y": int(ent["y"])}
        if isinstance(fallback_pos, dict) and "x" in fallback_pos and "y" in fallback_pos:
            return {"x": int(fallback_pos["x"]), "y": int(fallback_pos["y"])}
        return None

    def _approach_entity_resilient(
        self,
        char: dict[str, Any],
        entity_id: str,
        entity_pos: Optional[dict[str, Any]],
        *,
        adjacent: bool = True,
        world: Optional[dict[str, Any]] = None,
        interact_delay_multiplier: float = 0.35,
        max_no_path_retries: int = 2,
        retry_backoff_s: float = 0.4,
        include_npcs_blocked: Optional[bool] = None,
    ) -> tuple[bool, Optional[dict[str, Any]], dict[str, Any], Optional[str]]:
        """Safely approach & interact with an NPC/entity using BFS reachability, component rerouting, and bounded No-path recovery.

        Returns `(ok, snap, updated_char, error_msg)`. Never spams unreachable cells or crashes on `No path`.
        """
        char_id = str(char["id"])
        cur_char = char
        cur_map = str(cur_char.get("currentMapId") or "")
        live_world = world if isinstance(world, dict) else None
        inc_npcs = bool(adjacent) if include_npcs_blocked is None else bool(include_npcs_blocked)

        def _sync_context(w: Optional[dict[str, Any]]) -> tuple[str, dict[str, Any], int, int, Optional[dict[str, Any]], Optional[dict[str, int]], set[tuple[int, int]], set[tuple[int, int, int, int]]]:
            nonlocal cur_char, cur_map
            if isinstance(w, dict) and isinstance(w.get("character"), dict):
                cur_char = self._hydrate_char(w["character"])
                cur_map = str(cur_char.get("currentMapId") or cur_map)
            mdef_loc = self.catalog.maps.get(cur_map) or {}
            mw_loc, mh_loc = int(mdef_loc.get("width", 24)), int(mdef_loc.get("height", 24))
            cpos = cur_char.get("position") if isinstance(cur_char.get("position"), dict) else None
            adv = list(w.get("adventureEntities") or []) if isinstance(w, dict) else None
            tpos = self._resolve_live_entity_pos(entity_id, entity_pos, w)
            b_cells = self._map_blocked_positions(
                cur_map, adv, include_resources=True, include_npcs=inc_npcs
            )
            if not adjacent and tpos is not None:
                # Allow stepping onto non-adjacent target tile unless it is a static wall/resource
                pass
            b_edges = self.catalog.map_blocked_edges(cur_map)
            return cur_map, mdef_loc, mw_loc, mh_loc, cpos, tpos, b_cells, b_edges

        cur_map, _, mw, mh, cur_pos, target_pos, blocked, edges = _sync_context(live_world)
        if target_pos is None:
            try:
                live_world = self.client.get_world(char_id)
                cur_map, _, mw, mh, cur_pos, target_pos, blocked, edges = _sync_context(live_world)
            except Exception:
                pass
        if target_pos is None:
            return False, None, cur_char, f"Entity '{entity_id}' has no known position on {cur_map}"

        def _is_close_enough(cpos: Optional[dict[str, Any]], tpos: dict[str, int]) -> bool:
            d = self._manhattan_dist(cpos, tpos)
            if d is None:
                return False
            return (d == 1) if adjacent else (d <= 1)

        # Pre-check BFS reachability from current_pos; if separated by an obstacle/river (e.g. MW-06 (0,20)),
        # attempt a component-aware cross-map reroute to a reachable entrance BEFORE trying world.move.
        if cur_pos is not None:
            reach_cands = self.catalog.choose_reachable_cells(
                cur_map,
                target_pos,
                current_pos=cur_pos,
                adjacent=adjacent,
                blocked=blocked,
                blocked_edges=edges,
                map_width=mw,
                map_height=mh,
            )
            if not reach_cands:
                reroute = self.catalog.shortest_map_route(
                    cur_map,
                    cur_map,
                    start_pos=cur_pos,
                    goal_pos=target_pos,
                    adjacent=adjacent,
                )
                if reroute:
                    self.logger.emit(
                        "entity_component_reroute",
                        level="INFO",
                        char_id=char_id,
                        map_id=cur_map,
                        entity_id=entity_id,
                        from_pos=cur_pos,
                        target_pos=target_pos,
                        hops=len(reroute),
                        route=[h["to_map"] for h in reroute],
                    )
                    try:
                        self.client.travel_to_map(
                            char_id,
                            cur_map,
                            cur_map,
                            self.catalog,
                            current_pos=cur_pos,
                            goal_pos=target_pos,
                            goal_adjacent=adjacent,
                            on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
                        )
                        live_world = self.client.get_world(char_id)
                        cur_map, _, mw, mh, cur_pos, target_pos, blocked, edges = _sync_context(live_world)
                        if cur_char:
                            self._persist_char_state(cur_char)
                    except Exception as rexc:
                        self.logger.emit(
                            "entity_component_reroute_failed",
                            level="WARN",
                            char_id=char_id,
                            map_id=cur_map,
                            entity_id=entity_id,
                            error=str(rexc)[:240],
                        )
                        return False, None, cur_char, str(rexc)
                else:
                    # Truly no walkable path on this map or via exits; if already adjacent, try direct interact once
                    if _is_close_enough(cur_pos, target_pos):
                        try:
                            snap = self.client.world_interact(char_id, entity_id)
                            if isinstance(snap, dict) and isinstance(snap.get("character"), dict):
                                cur_char = self._hydrate_char(snap["character"])
                                self._persist_char_state(cur_char)
                            return True, snap, cur_char, None
                        except ColyseusCommandError as iexc:
                            self.logger.emit(
                                "entity_unreachable_no_path",
                                level="WARN",
                                char_id=char_id,
                                map_id=cur_map,
                                entity_id=entity_id,
                                char_pos=cur_pos,
                                target_pos=target_pos,
                                error=str(iexc)[:240],
                            )
                            return False, None, cur_char, str(iexc)
                    self.logger.emit(
                        "entity_unreachable_no_path",
                        level="WARN",
                        char_id=char_id,
                        map_id=cur_map,
                        entity_id=entity_id,
                        char_pos=cur_pos,
                        target_pos=target_pos,
                        error="No BFS-reachable cell reaches entity",
                    )
                    return False, None, cur_char, "No path reaches that cell."

        if target_pos is None:
            return False, None, cur_char, f"Entity '{entity_id}' lost after reroute"

        last_err: Optional[Exception] = None
        identical_refresh_retries = 0
        max_retries = max(0, int(max_no_path_retries))
        for attempt in range(max_retries + 1):
            prev_sig = (
                cur_map,
                (int(cur_pos["x"]), int(cur_pos["y"])) if isinstance(cur_pos, dict) and "x" in cur_pos and "y" in cur_pos else None,
                (int(target_pos["x"]), int(target_pos["y"])),
                len(blocked),
            )
            try:
                snap = self.client.approach_and_interact(
                    char_id,
                    entity_id,
                    target_pos,
                    adjacent=adjacent,
                    current_pos=cur_pos,
                    map_width=mw,
                    map_height=mh,
                    interact_delay_multiplier=interact_delay_multiplier,
                    blocked_positions=blocked,
                    blocked_edges=edges,
                    allow_interact_if_close=True,
                )
                if isinstance(snap, dict) and isinstance(snap.get("character"), dict):
                    cur_char = self._hydrate_char(snap["character"])
                    self._persist_char_state(cur_char)
                return True, snap, cur_char, None
            except ColyseusCommandError as exc:
                if not DawnGlassClient.is_no_path_error(exc):
                    raise
                last_err = exc
                self.logger.emit(
                    "entity_approach_no_path_retry",
                    level="WARN",
                    char_id=char_id,
                    map_id=cur_map,
                    entity_id=entity_id,
                    attempt=attempt + 1,
                    max_attempts=max_retries + 1,
                    char_pos=cur_pos,
                    target_pos=target_pos,
                    error=str(exc)[:240],
                )
                if attempt >= max_retries:
                    break
                wait_s = self.scheduler.clamp_delay_to_active_window(
                    min(2.0, max(0.0, float(retry_backoff_s)) * (attempt + 1))
                )
                if wait_s > 0.0:
                    time.sleep(wait_s)
                # Refresh world/map snapshot before next retry
                try:
                    live_world = self.client.get_world(char_id)
                    cur_map, _, mw, mh, cur_pos, new_tpos, blocked, edges = _sync_context(live_world)
                    if new_tpos is not None:
                        target_pos = new_tpos
                except Exception as wexc:
                    self.logger.emit(
                        "entity_approach_refresh_warn",
                        level="WARN",
                        char_id=char_id,
                        entity_id=entity_id,
                        error=str(wexc)[:200],
                    )
                # If already close enough after refresh, try direct world.interact once
                if _is_close_enough(cur_pos, target_pos):
                    try:
                        snap = self.client.world_interact(char_id, entity_id)
                        if isinstance(snap, dict) and isinstance(snap.get("character"), dict):
                            cur_char = self._hydrate_char(snap["character"])
                            self._persist_char_state(cur_char)
                        return True, snap, cur_char, None
                    except ColyseusCommandError as iexc:
                        last_err = iexc
                new_sig = (
                    cur_map,
                    (int(cur_pos["x"]), int(cur_pos["y"])) if isinstance(cur_pos, dict) and "x" in cur_pos and "y" in cur_pos else None,
                    (int(target_pos["x"]), int(target_pos["y"])),
                    len(blocked),
                )
                if new_sig == prev_sig:
                    identical_refresh_retries += 1
                    # Allow at most 1 post-refresh retry on unchanged snapshot (handles transient dynamic obstacle)
                    if identical_refresh_retries > 1:
                        break

        self.logger.emit(
            "entity_unreachable_no_path",
            level="WARN",
            char_id=char_id,
            map_id=cur_map,
            entity_id=entity_id,
            char_pos=cur_pos,
            target_pos=target_pos,
            error=str(last_err or "No path reaches that cell.")[:240],
        )
        return False, None, cur_char, str(last_err or "No path reaches that cell.")

    def _active_too_far_skips(self) -> set[str]:
        now = time.monotonic()
        expired = [eid for eid, until in self._too_far_skip_until.items() if until <= now]
        for eid in expired:
            self._too_far_skip_until.pop(eid, None)
        return set(self._too_far_skip_until.keys())

    def _apply_live_encounters_to_char(self, char: dict[str, Any]) -> dict[str, Any]:
        """Merge latest Colyseus `world.encounters` positions into character snapshot copy."""
        char_id = str(char.get("id") or "")
        cur_map = str(char.get("currentMapId") or "")
        if not char_id or not cur_map:
            return char
        pushed = self.client.get_latest_map_encounters(char_id, cur_map)
        if not pushed:
            return char
        by_id = {str(g.get("id") or ""): g for g in pushed if g.get("id")}
        adv = dict(char.get("adventureQuest") or {})
        groups = list(adv.get("encounterGroups") or [])
        updated_groups = []
        seen_ids: set[str] = set()
        for g in groups:
            gid = str(g.get("id") or "")
            if g.get("mapId") == cur_map and gid in by_id:
                merged = dict(g)
                if isinstance(by_id[gid].get("position"), dict):
                    merged["position"] = dict(by_id[gid]["position"])
                if "respawnAt" in by_id[gid]:
                    merged["respawnAt"] = by_id[gid]["respawnAt"]
                updated_groups.append(merged)
                seen_ids.add(gid)
            else:
                updated_groups.append(g)
        for gid, pg in by_id.items():
            if gid not in seen_ids and pg.get("mapId") == cur_map:
                updated_groups.append(dict(pg))
        adv["encounterGroups"] = updated_groups
        out = dict(char)
        out["adventureQuest"] = adv
        return out

    def _engage_encounter_group(
        self,
        char: dict[str, Any],
        group: dict[str, Any],
        primary_elem: str,
        attrs: dict[str, int],
        *,
        adventure_entities: Optional[list[dict[str, Any]]] = None,
        max_too_far_retries: int = 3,
        too_far_backoff_base_s: float = 0.35,
        max_encounter_required_retries: int = 2,
        encounter_required_backoff_base_s: float = 0.35,
        max_gateway_retries: int = 2,
        gateway_retry_base_s: float = 10.0,
        gateway_retry_max_s: float = 20.0,
        gateway_retry_jitter_s: float = 2.0,
        gateway_sleeper: Optional[Callable[[float], None]] = None,
        is_dungeon: bool = False,
    ) -> dict[str, Any]:
        """Approach encounter group -> verify pos/cooldown -> world.interact -> start_battle with bounded TOO_FAR & ENCOUNTER_REQUIRED retry."""
        char_id = char["id"]
        enc_id = str(group.get("id") or "").strip() if isinstance(group, dict) else ""
        cur_map = str(char.get("currentMapId", ""))
        if not enc_id:
            self.logger.emit(
                "start_battle_encounter_required_missing_id",
                level="WARN",
                char_id=char_id,
                map_id=cur_map,
            )
            return {"status": "encounter_unavailable", "encounter_id": ""}
        in_dungeon = bool(is_dungeon or self._find_dungeon_by_map(cur_map)[0])
        mdef = self.catalog.maps.get(cur_map) or {}
        mw, mh = int(mdef.get("width", 24)), int(mdef.get("height", 24))
        blocked_positions = self._map_blocked_positions(cur_map, adventure_entities)
        blocked_edges = self.catalog.map_blocked_edges(cur_map)
        cur_pos: Optional[dict[str, Any]] = dict(char["position"]) if isinstance(char.get("position"), dict) else None
        raw_pos = group.get("position") if isinstance(group, dict) else None
        target_pos: Optional[dict[str, Any]] = dict(raw_pos) if isinstance(raw_pos, dict) else None

        # Honor any active movement cooldown already present on the character snapshot
        self.client._record_movement_cooldown(char_id, char)
        self.client.wait_movement_ready(char_id)

        def _is_roaming_group_still_safe(candidate_grp: Optional[dict[str, Any]]) -> bool:
            """V4.0 pre-engage safety gate: re-verify live roaming composition before approach/start_battle."""
            if in_dungeon or not isinstance(candidate_grp, dict):
                return True
            if not candidate_grp.get("enemyEncounterTypes") and not candidate_grp.get("encounterType"):
                return True
            cur_lv_g = int(char.get("level", 1))
            cur_max_hp_g = self._char_max_hp(char) or None
            cur_hp_g = int(char.get("hp", cur_max_hp_g or 0)) if cur_max_hp_g else None
            return self.strategy.is_encounter_group_safe(
                candidate_grp,
                cur_lv_g,
                blacklisted_keys=self._active_lost_encounter_keys(),
                consecutive_losses=int(self.state.data.get("consecutive_losses", 0)),
                primary_element=primary_elem,
                player_max_hp=cur_max_hp_g,
                player_hp=cur_hp_g,
            )

        # V4.1: Always gate initial roaming group composition before approach even when pushed_grp is absent
        if not _is_roaming_group_still_safe(group):
            self.logger.emit(
                "encounter_became_unsafe_before_start",
                level="INFO",
                char_id=char_id,
                map_id=cur_map,
                encounter_id=enc_id,
                enemies=group.get("enemyEncounterTypes") or [group.get("encounterType")],
                stage="entry",
            )
            return {"status": "encounter_unsafe", "encounter_id": enc_id}

        # Pull freshest pushed encounter position & composition before initial walk (roaming groups move/respawn)
        pushed_grp = self.client.get_latest_encounter_group(char_id, cur_map, enc_id)
        if pushed_grp:
            if int(pushed_grp.get("respawnAt") or 0) > int(time.time() * 1000):
                self.logger.emit("encounter_unavailable_before_approach", level="INFO", char_id=char_id, encounter_id=enc_id)
                return {"status": "encounter_unavailable", "encounter_id": enc_id}
            if not _is_roaming_group_still_safe(pushed_grp):
                self.logger.emit(
                    "encounter_became_unsafe_before_start",
                    level="INFO",
                    char_id=char_id,
                    map_id=cur_map,
                    encounter_id=enc_id,
                    enemies=pushed_grp.get("enemyEncounterTypes") or [pushed_grp.get("encounterType")],
                    stage="before_approach",
                )
                return {"status": "encounter_unsafe", "encounter_id": enc_id}
            if pushed_grp.get("enemyEncounterTypes"):
                group = dict(group, enemyEncounterTypes=list(pushed_grp["enemyEncounterTypes"]), size=len(pushed_grp["enemyEncounterTypes"]))
            if isinstance(pushed_grp.get("position"), dict):
                target_pos = dict(pushed_grp["position"])

        if target_pos is None:
            self.logger.emit("encounter_unavailable_before_approach", level="INFO", char_id=char_id, encounter_id=enc_id)
            return {"status": "encounter_unavailable", "encounter_id": enc_id}

        def _sync_from_snapshot(
            snap: Any,
            *,
            treat_empty_map_groups_as_gone: bool = False,
        ) -> tuple[Optional[dict[str, Any]], bool]:
            nonlocal cur_pos, target_pos, blocked_positions
            if not isinstance(snap, dict):
                return None, False
            snap_char = snap.get("character")
            if isinstance(snap_char, dict):
                if isinstance(snap_char.get("position"), dict):
                    cur_pos = dict(snap_char["position"])
                self.client._record_movement_cooldown(char_id, snap_char)
                self.client.wait_movement_ready(char_id)
            if isinstance(snap.get("adventureEntities"), list) and snap["adventureEntities"]:
                blocked_positions = self._map_blocked_positions(cur_map, snap["adventureEntities"])
            latest_grp = self.client.get_latest_encounter_group(char_id, cur_map, enc_id, snap=snap)
            if latest_grp:
                if int(latest_grp.get("respawnAt") or 0) > int(time.time() * 1000):
                    return latest_grp, True
                if isinstance(latest_grp.get("position"), dict):
                    target_pos = dict(latest_grp["position"])
                return latest_grp, False
            # If pushed map encounters or snapshot explicitly listed map encounter groups and ours vanished, treat as unavailable
            pushed_map = self.client.get_latest_map_encounters(char_id, cur_map)
            if isinstance(pushed_map, list) and pushed_map:
                if not any(str(g.get("id") or "") == enc_id for g in pushed_map):
                    return None, True
            if isinstance(snap_char, dict):
                adv_quest = snap_char.get("adventureQuest")
                if isinstance(adv_quest, dict) and "encounterGroups" in adv_quest:
                    adv_groups = adv_quest.get("encounterGroups")
                    if isinstance(adv_groups, list):
                        same_map = [g for g in adv_groups if g.get("mapId") == cur_map]
                        if same_map and not any(str(g.get("id") or "") == enc_id for g in same_map):
                            return None, True
                        if treat_empty_map_groups_as_gone and not same_map:
                            return None, True
            return None, False

        def _do_approach(*, adjacent: bool = False, force_move: bool = False, delay_mult: float = 0.12) -> Optional[dict[str, Any]]:
            snap = self.client.approach_and_interact(
                char_id,
                enc_id,
                target_pos,
                adjacent=adjacent,
                current_pos=cur_pos,
                map_width=mw,
                map_height=mh,
                interact_delay_multiplier=delay_mult,
                blocked_positions=blocked_positions,
                blocked_edges=blocked_edges,
                force_move=force_move,
            )
            return snap if isinstance(snap, dict) else None

        # Initial approach (matches frontend `Gn()`: exact cell dist=0, adjacent dist=1 if resource-occupied)
        try:
            snap = _do_approach(adjacent=False, force_move=False, delay_mult=0.12)
            latest_after_approach, gone = _sync_from_snapshot(snap)
            if gone:
                self.logger.emit("encounter_unavailable_after_approach", level="INFO", char_id=char_id, encounter_id=enc_id)
                return {"status": "encounter_unavailable", "encounter_id": enc_id}
            if latest_after_approach and not _is_roaming_group_still_safe(latest_after_approach):
                self.logger.emit(
                    "encounter_became_unsafe_before_start",
                    level="INFO",
                    char_id=char_id,
                    map_id=cur_map,
                    encounter_id=enc_id,
                    enemies=latest_after_approach.get("enemyEncounterTypes") or [latest_after_approach.get("encounterType")],
                    stage="after_approach",
                )
                return {"status": "encounter_unsafe", "encounter_id": enc_id}
            # If roaming encounter drifted > 1 tile while we walked, do one quick pre-start catch-up move
            dist_after = self._manhattan_dist(cur_pos, target_pos)
            if dist_after is not None and dist_after > 1:
                self.logger.emit(
                    "encounter_drifted_before_start",
                    level="INFO",
                    char_id=char_id,
                    encounter_id=enc_id,
                    char_pos=cur_pos,
                    target_pos=target_pos,
                    distance=dist_after,
                )
                snap = _do_approach(adjacent=False, force_move=False, delay_mult=0.08)
                latest_after_catchup, gone = _sync_from_snapshot(snap)
                if gone:
                    return {"status": "encounter_unavailable", "encounter_id": enc_id}
                if latest_after_catchup and not _is_roaming_group_still_safe(latest_after_catchup):
                    self.logger.emit(
                        "encounter_became_unsafe_before_start",
                        level="INFO",
                        char_id=char_id,
                        map_id=cur_map,
                        encounter_id=enc_id,
                        enemies=latest_after_catchup.get("enemyEncounterTypes") or [latest_after_catchup.get("encounterType")],
                        stage="after_catchup",
                    )
                    return {"status": "encounter_unsafe", "encounter_id": enc_id}
        except ColyseusCommandError as exc:
            if self._is_finish_current_battle_error(exc):
                self.logger.emit(
                    "encounter_interact_blocked_active_battle",
                    level="INFO",
                    char_id=char_id,
                    encounter_id=enc_id,
                    in_dungeon=in_dungeon,
                    error=str(exc)[:200],
                )
                existing = self._get_server_active_battle(char_id)
                if existing is not None:
                    return self._reconcile_active_battle(
                        char_id,
                        primary_elem,
                        attrs,
                        active_battle=existing,
                        in_dungeon=in_dungeon,
                        cur_map=cur_map,
                    )
                return {
                    "status": "active_battle_pending",
                    "server_active": True,
                    "encounter_id": enc_id,
                }
            if not self._is_colyseus_too_far_error(exc):
                msg_low = str(exc).lower()
                if any(tok in msg_low for tok in ("not found", "unavailable", "respawn", "missing", "already in battle")):
                    self.logger.emit("encounter_interact_unavailable", level="WARN", char_id=char_id, encounter_id=enc_id, error=str(exc))
                    return {"status": "encounter_unavailable", "encounter_id": enc_id}
                raise
            # Proximity error on initial interact -> fall into bounded retry loop below
            self.logger.emit(
                "approach_interact_too_far",
                level="INFO",
                char_id=char_id,
                encounter_id=enc_id,
                char_pos=cur_pos,
                target_pos=target_pos,
                error=str(exc),
            )

        # Short natural pause (capped so roaming encounters don't walk out of range before start_battle)
        self.scheduler.sleep_human(multiplier=0.15)

        max_retries = max(0, int(max_too_far_retries))
        max_enc_req_retries = max(0, int(max_encounter_required_retries))
        max_gw_retries = max(0, int(max_gateway_retries))
        too_far_attempts = 0
        enc_req_attempts = 0
        gw_attempts = 0
        last_gw_status = 0
        battle: Optional[dict[str, Any]] = None
        for _ in range(max_retries + max_enc_req_retries + max_gw_retries + 2):
            self.client.wait_movement_ready(char_id)
            latest_pre_start = self.client.get_latest_encounter_group(char_id, cur_map, enc_id)
            if latest_pre_start:
                if int(latest_pre_start.get("respawnAt") or 0) > int(time.time() * 1000):
                    return {"status": "encounter_unavailable", "encounter_id": enc_id}
                if not _is_roaming_group_still_safe(latest_pre_start):
                    self.logger.emit(
                        "encounter_became_unsafe_before_start",
                        level="INFO",
                        char_id=char_id,
                        map_id=cur_map,
                        encounter_id=enc_id,
                        enemies=latest_pre_start.get("enemyEncounterTypes") or [latest_pre_start.get("encounterType")],
                        stage="pre_start",
                    )
                    return {"status": "encounter_unsafe", "encounter_id": enc_id}
                if latest_pre_start.get("enemyEncounterTypes"):
                    group = dict(group, enemyEncounterTypes=list(latest_pre_start["enemyEncounterTypes"]), size=len(latest_pre_start["enemyEncounterTypes"]))
            try:
                battle = self.client.start_battle(char_id, enc_id)
                if gw_attempts > 0:
                    self.logger.emit(
                        "start_battle_gateway_recovered",
                        level="INFO",
                        char_id=char_id,
                        encounter_id=enc_id,
                        attempt=gw_attempts,
                        max_retries=max_gw_retries,
                        last_status=last_gw_status,
                    )
                break
            except ApiHttpError as exc:
                if exc.status in (502, 503, 504):
                    # V3.9: Check authoritative active battle BEFORE retrying to prevent duplicate battle creation
                    existing_gw = self._get_server_active_battle(char_id)
                    if existing_gw is not None and not self._is_battle_completed(existing_gw):
                        self.logger.emit(
                            "start_battle_gateway_existing_battle",
                            level="INFO",
                            char_id=char_id,
                            encounter_id=enc_id,
                            status=exc.status,
                            attempt=gw_attempts + 1,
                            battle_id=existing_gw.get("battleId") or existing_gw.get("id"),
                        )
                        if (not in_dungeon) and self._is_aborted_battle(char_id, existing_gw):
                            return {"status": "aborted_battle_skipped", "encounter_id": enc_id}
                        res_existing = self._reconcile_active_battle(
                            char_id,
                            primary_elem,
                            attrs,
                            active_battle=existing_gw,
                            in_dungeon=in_dungeon,
                            cur_map=cur_map,
                        )
                        if res_existing.get("server_active") or str(res_existing.get("status") or "").lower() in (
                            "active_battle_pending",
                            "active_battle_backoff",
                        ):
                            return res_existing
                        if res_existing.get("aborted") or (not self._is_battle_completed(res_existing)):
                            if (not in_dungeon) and res_existing.get("status") != "ownership_mismatch":
                                self._record_overland_encounter_abort(
                                    char_id, cur_map, None, battle=res_existing,
                                    reason=str(res_existing.get("status") or "aborted"),
                                )
                        elif (not in_dungeon) and str(res_existing.get("winner") or "").lower() == "enemy":
                            self._record_overland_encounter_loss(char_id, cur_map, None, battle=res_existing)
                        elif (not in_dungeon) and str(res_existing.get("winner") or "").lower() == "player":
                            self._clear_aborted_encounter_on_win(char_id, cur_map, None, battle=res_existing)
                        return res_existing
                    gw_attempts += 1
                    last_gw_status = int(exc.status)
                    if gw_attempts <= max_gw_retries and self.scheduler.is_within_active_hours():
                        base_s = min(
                            max(0.0, float(gateway_retry_max_s)),
                            max(0.0, float(gateway_retry_base_s)) * (1.5 ** (gw_attempts - 1)),
                        )
                        jit_s = (
                            random.uniform(0.0, max(0.0, float(gateway_retry_jitter_s)))
                            if float(gateway_retry_jitter_s) > 0
                            else 0.0
                        )
                        raw_wait_s = min(max(0.0, float(gateway_retry_max_s)), base_s + jit_s)
                        wait_s = self.scheduler.clamp_delay_to_active_window(raw_wait_s)
                        self.logger.emit(
                            "start_battle_gateway_retry",
                            level="WARN",
                            char_id=char_id,
                            encounter_id=enc_id,
                            status=exc.status,
                            attempt=gw_attempts,
                            max_retries=max_gw_retries,
                            wait_s=round(wait_s, 2),
                        )
                        if wait_s > 0.0:
                            (gateway_sleeper or time.sleep)(wait_s)
                        if not self.scheduler.is_within_active_hours():
                            raise
                        # Re-check authoritative battle after backoff in case origin finished the earlier start
                        existing_post = self._get_server_active_battle(char_id)
                        if existing_post is not None and not self._is_battle_completed(existing_post):
                            self.logger.emit(
                                "start_battle_gateway_existing_battle",
                                level="INFO",
                                char_id=char_id,
                                encounter_id=enc_id,
                                status=exc.status,
                                attempt=gw_attempts,
                                battle_id=existing_post.get("battleId") or existing_post.get("id"),
                            )
                            return self._reconcile_active_battle(
                                char_id,
                                primary_elem,
                                attrs,
                                active_battle=existing_post,
                                in_dungeon=in_dungeon,
                                cur_map=cur_map,
                            )
                        continue
                    self.logger.emit(
                        "start_battle_gateway_exhausted",
                        level="WARN",
                        char_id=char_id,
                        encounter_id=enc_id,
                        status=exc.status,
                        attempts=gw_attempts,
                        max_retries=max_gw_retries,
                    )
                    raise

                if exc.status == 409:
                    # Either already in battle or encounter was taken/on cooldown
                    self.logger.emit("start_battle_conflict", level="WARN", char_id=char_id, encounter_id=enc_id, error=str(exc))
                    try:
                        existing = self.client.get_battle(char_id)
                        if existing and not self._is_battle_completed(existing):
                            if (not in_dungeon) and self._is_aborted_battle(char_id, existing):
                                self.logger.emit(
                                    "aborted_battle_skipped",
                                    level="WARN",
                                    char_id=char_id,
                                    battle_id=existing.get("battleId") or existing.get("id"),
                                    phase=existing.get("phase"),
                                    context="start_battle_conflict",
                                )
                                return {"status": "aborted_battle_skipped", "encounter_id": enc_id}
                            res_existing = self._reconcile_active_battle(
                                char_id,
                                primary_elem,
                                attrs,
                                active_battle=existing,
                                in_dungeon=in_dungeon,
                                cur_map=cur_map,
                            )
                            if res_existing.get("server_active") or str(res_existing.get("status") or "").lower() in (
                                "active_battle_pending",
                                "active_battle_backoff",
                            ):
                                return res_existing
                            if res_existing.get("aborted") or (
                                not self._is_battle_completed(res_existing)
                            ):
                                if (not in_dungeon) and res_existing.get("status") != "ownership_mismatch":
                                    self._record_overland_encounter_abort(
                                        char_id, cur_map, None, battle=res_existing,
                                        reason=str(res_existing.get("status") or "aborted"),
                                    )
                            elif (not in_dungeon) and str(res_existing.get("winner") or "").lower() == "enemy":
                                self._record_overland_encounter_loss(char_id, cur_map, None, battle=res_existing)
                            elif (not in_dungeon) and str(res_existing.get("winner") or "").lower() == "player":
                                self._clear_aborted_encounter_on_win(char_id, cur_map, None, battle=res_existing)
                            return res_existing
                    except Exception:
                        pass
                    time.sleep(1.5)
                    return {"status": "conflict_skipped", "encounter_id": enc_id}

                if self._is_encounter_required_error(exc):
                    enc_req_attempts += 1
                    if enc_req_attempts <= max_enc_req_retries:
                        self.logger.emit(
                            "start_battle_encounter_required_retry",
                            level="WARN",
                            char_id=char_id,
                            encounter_id=enc_id,
                            attempt=enc_req_attempts,
                            max_retries=max_enc_req_retries,
                            char_pos=cur_pos,
                            target_pos=target_pos,
                            error=str(exc),
                        )
                        backoff_s = min(1.5, max(0.0, float(encounter_required_backoff_base_s)) * enc_req_attempts)
                        if backoff_s > 0:
                            time.sleep(backoff_s)

                        # Refresh authoritative world state + latest roaming encounter
                        try:
                            world_now = self.client.get_world(char_id)
                            latest_er, gone = _sync_from_snapshot(
                                world_now,
                                treat_empty_map_groups_as_gone=not in_dungeon,
                            )
                            if gone:
                                self.logger.emit(
                                    "start_battle_encounter_required_gone",
                                    level="INFO",
                                    char_id=char_id,
                                    encounter_id=enc_id,
                                    attempt=enc_req_attempts,
                                )
                                return {
                                    "status": "encounter_unavailable",
                                    "encounter_id": enc_id,
                                    "encounter_required_attempts": enc_req_attempts,
                                }
                            if latest_er and not _is_roaming_group_still_safe(latest_er):
                                self.logger.emit(
                                    "encounter_became_unsafe_before_start",
                                    level="INFO",
                                    char_id=char_id,
                                    map_id=cur_map,
                                    encounter_id=enc_id,
                                    enemies=latest_er.get("enemyEncounterTypes") or [latest_er.get("encounterType")],
                                    stage="encounter_required_retry",
                                )
                                return {
                                    "status": "encounter_unsafe",
                                    "encounter_id": enc_id,
                                    "encounter_required_attempts": enc_req_attempts,
                                }
                        except Exception as wexc:
                            self.logger.emit(
                                "start_battle_encounter_required_refresh_warn",
                                level="WARN",
                                char_id=char_id,
                                encounter_id=enc_id,
                                attempt=enc_req_attempts,
                                error=str(wexc),
                            )

                        # Re-approach updated encounter position (force move; adjacent fallback on final retry if same tile)
                        same_tile = cur_pos is not None and self._manhattan_dist(cur_pos, target_pos) == 0
                        use_adjacent = bool(same_tile and enc_req_attempts == max_enc_req_retries)
                        try:
                            snap = _do_approach(
                                adjacent=use_adjacent,
                                force_move=True,
                                delay_mult=0.08,
                            )
                            latest_er2, gone = _sync_from_snapshot(snap)
                            if gone:
                                self.logger.emit(
                                    "start_battle_encounter_required_gone",
                                    level="INFO",
                                    char_id=char_id,
                                    encounter_id=enc_id,
                                    attempt=enc_req_attempts,
                                )
                                return {
                                    "status": "encounter_unavailable",
                                    "encounter_id": enc_id,
                                    "encounter_required_attempts": enc_req_attempts,
                                }
                            if latest_er2 and not _is_roaming_group_still_safe(latest_er2):
                                self.logger.emit(
                                    "encounter_became_unsafe_before_start",
                                    level="INFO",
                                    char_id=char_id,
                                    map_id=cur_map,
                                    encounter_id=enc_id,
                                    enemies=latest_er2.get("enemyEncounterTypes") or [latest_er2.get("encounterType")],
                                    stage="encounter_required_reapproach",
                                )
                                return {
                                    "status": "encounter_unsafe",
                                    "encounter_id": enc_id,
                                    "encounter_required_attempts": enc_req_attempts,
                                }
                        except ColyseusCommandError as mexc:
                            msg_low = str(mexc).lower()
                            if any(tok in msg_low for tok in ("not found", "unavailable", "respawn", "missing", "already in battle")):
                                self.logger.emit(
                                    "start_battle_encounter_required_gone",
                                    level="INFO",
                                    char_id=char_id,
                                    encounter_id=enc_id,
                                    attempt=enc_req_attempts,
                                    error=str(mexc),
                                )
                                return {
                                    "status": "encounter_unavailable",
                                    "encounter_id": enc_id,
                                    "encounter_required_attempts": enc_req_attempts,
                                }
                            self.logger.emit(
                                "start_battle_encounter_required_reapproach_warn",
                                level="WARN",
                                char_id=char_id,
                                encounter_id=enc_id,
                                attempt=enc_req_attempts,
                                error=str(mexc),
                            )
                        continue

                    # Retries exhausted -> soft skip encounter cleanly (no ERROR, no consecutive_errors increment)
                    self.logger.emit(
                        "start_battle_encounter_required_skipped",
                        level="WARN",
                        char_id=char_id,
                        encounter_id=enc_id,
                        attempts=enc_req_attempts,
                        char_pos=cur_pos,
                        target_pos=target_pos,
                        error=str(exc),
                    )
                    self._too_far_skip_until[enc_id] = time.monotonic() + 30.0
                    return {
                        "status": "encounter_required_skipped",
                        "encounter_id": enc_id,
                        "encounter_required_attempts": enc_req_attempts,
                        "error": str(exc),
                    }

                if not self._is_too_far_error(exc):
                    raise

                too_far_attempts += 1
                retry_num = too_far_attempts
                if too_far_attempts <= max_retries:
                    self.logger.emit(
                        "start_battle_too_far_retry",
                        level="INFO",
                        char_id=char_id,
                        encounter_id=enc_id,
                        attempt=retry_num,
                        max_retries=max_retries,
                        char_pos=cur_pos,
                        target_pos=target_pos,
                        error=str(exc),
                    )
                    backoff_s = min(1.5, max(0.0, float(too_far_backoff_base_s)) * retry_num)
                    if backoff_s > 0:
                        time.sleep(backoff_s)

                    # Refresh authoritative world state (player pos, cooldown, latest roaming encounter pos)
                    try:
                        world_now = self.client.get_world(char_id)
                        latest_tf, gone = _sync_from_snapshot(world_now)
                        if gone:
                            self.logger.emit(
                                "start_battle_too_far_encounter_gone",
                                level="WARN",
                                char_id=char_id,
                                encounter_id=enc_id,
                                attempt=retry_num,
                            )
                            return {
                                "status": "encounter_unavailable",
                                "encounter_id": enc_id,
                                "too_far_attempts": retry_num,
                            }
                        if latest_tf and not _is_roaming_group_still_safe(latest_tf):
                            self.logger.emit(
                                "encounter_became_unsafe_before_start",
                                level="INFO",
                                char_id=char_id,
                                map_id=cur_map,
                                encounter_id=enc_id,
                                enemies=latest_tf.get("enemyEncounterTypes") or [latest_tf.get("encounterType")],
                                stage="too_far_retry",
                            )
                            return {
                                "status": "encounter_unsafe",
                                "encounter_id": enc_id,
                                "too_far_attempts": retry_num,
                            }
                    except Exception as wexc:
                        self.logger.emit(
                            "start_battle_too_far_refresh_warn",
                            level="WARN",
                            char_id=char_id,
                            encounter_id=enc_id,
                            error=str(wexc),
                        )

                    # Move closer to updated encounter position; force move if snapshot claims same tile
                    same_tile = cur_pos is not None and self._manhattan_dist(cur_pos, target_pos) == 0
                    use_adjacent = bool(same_tile and too_far_attempts == max_retries)
                    try:
                        snap = _do_approach(
                            adjacent=use_adjacent,
                            force_move=True,
                            delay_mult=0.08,
                        )
                        latest_tf2, gone = _sync_from_snapshot(snap)
                        if gone:
                            return {
                                "status": "encounter_unavailable",
                                "encounter_id": enc_id,
                                "too_far_attempts": retry_num,
                            }
                        if latest_tf2 and not _is_roaming_group_still_safe(latest_tf2):
                            self.logger.emit(
                                "encounter_became_unsafe_before_start",
                                level="INFO",
                                char_id=char_id,
                                map_id=cur_map,
                                encounter_id=enc_id,
                                enemies=latest_tf2.get("enemyEncounterTypes") or [latest_tf2.get("encounterType")],
                                stage="too_far_reapproach",
                            )
                            return {
                                "status": "encounter_unsafe",
                                "encounter_id": enc_id,
                                "too_far_attempts": retry_num,
                            }
                    except ColyseusCommandError as mexc:
                        self.logger.emit(
                            "start_battle_too_far_reapproach_warn",
                            level="WARN",
                            char_id=char_id,
                            encounter_id=enc_id,
                            attempt=retry_num,
                            error=str(mexc),
                        )
                    continue

                # Retries exhausted -> log ERROR, record consecutive_errors, skip encounter cleanly (no crash)
                self.logger.emit(
                    "start_battle_too_far_exhausted",
                    level="ERROR",
                    char_id=char_id,
                    encounter_id=enc_id,
                    attempts=retry_num,
                    char_pos=cur_pos,
                    target_pos=target_pos,
                    error=str(exc),
                )
                self.state.update(
                    consecutive_errors=int(self.state.data.get("consecutive_errors", 0)) + 1,
                    last_error=str(exc),
                )
                self._save_active_char_state()
                self._too_far_skip_until[enc_id] = time.monotonic() + 30.0
                return {
                    "status": "too_far_skipped",
                    "encounter_id": enc_id,
                    "too_far_attempts": retry_num,
                    "error": str(exc),
                }

        if battle is None:
            if enc_req_attempts > 0:
                self._too_far_skip_until[enc_id] = time.monotonic() + 30.0
                return {
                    "status": "encounter_required_skipped",
                    "encounter_id": enc_id,
                    "encounter_required_attempts": enc_req_attempts,
                }
            return {"status": "too_far_skipped", "encounter_id": enc_id, "too_far_attempts": max_retries + 1}

        self.logger.emit(
            "battle_started",
            char_id=char_id,
            encounter_id=enc_id,
            encounter_type=group.get("encounterType"),
            group_size=group.get("size"),
            battle_id=battle.get("battleId") or battle.get("id"),
            challenge_id=(battle.get("challenge") or {}).get("id") if isinstance(battle.get("challenge"), dict) else None,
        )
        if not in_dungeon:
            self.state.update(last_battle_encounter_id=enc_id or None, last_battle_map_id=cur_map or None)
            self._save_active_char_state()
        res = self._run_battle_to_completion(char_id, primary_elem, attrs, initial_battle=battle)
        if res.get("server_active") or str(res.get("status") or "").lower() in (
            "active_battle_pending",
            "active_battle_backoff",
        ):
            return res
        if res.get("aborted") or (res.get("phase") != "COMPLETED" and res.get("winner") is None):
            if (not in_dungeon) and res.get("status") != "ownership_mismatch":
                self._record_overland_encounter_abort(
                    char_id, cur_map, group, battle=res, reason=str(res.get("status") or "aborted")
                )
        elif (not in_dungeon) and str(res.get("winner") or "").lower() == "enemy":
            self._record_overland_encounter_loss(char_id, cur_map, group, battle=res)
        elif (not in_dungeon) and str(res.get("winner") or "").lower() == "player":
            self._clear_aborted_encounter_on_win(char_id, cur_map, group, battle=res)
        if not in_dungeon and (res.get("phase") == "COMPLETED" or res.get("aborted")):
            self.state.update(last_battle_encounter_id=None, last_battle_map_id=None)
            self._save_active_char_state()
        return res

    def _resource_spec_for_entity(self, map_id: str, ent: dict[str, Any]) -> Optional[dict[str, Any]]:
        eid = str(ent.get("id") or "")
        mdef = self.catalog.maps.get(map_id) or {}
        for r in mdef.get("resources") or []:
            if str(r.get("id")) == eid:
                return r
        ename = str(ent.get("name") or "").lower()
        for rid, spec in (self.catalog._resource_specs or {}).items():
            item_name = str((self.catalog.items.get(rid) or {}).get("name", "")).lower()
            if (rid and rid in eid) or (ename and ename == item_name):
                return spec
        return None

    def _set_node_cooldown(self, entity_id: str, resource_id: Optional[str]) -> None:
        spec = self.catalog.resource_spec(resource_id or "") or {}
        respawn = spec.get("respawnSeconds") or [90, 150]
        cd_s = int(respawn[0]) if isinstance(respawn, (list, tuple)) and respawn else 90
        self._node_cooldown_until[str(entity_id)] = time.time() + max(30, cd_s)

    def _active_node_cooldown_ids(self, char_id: str = "", cur_map: str = "") -> set[str]:
        """Return resource entity IDs currently on local cooldown or WS-reported unavailable."""
        now = time.time()
        expired = [eid for eid, until in self._node_cooldown_until.items() if float(until) <= now]
        for eid in expired:
            self._node_cooldown_until.pop(eid, None)
        out = set(self._node_cooldown_until.keys())
        if char_id and cur_map:
            now_ms = int(now * 1000)
            try:
                ws_ready_at = self.client.get_latest_map_resources(char_id, cur_map) or {}
            except Exception:
                ws_ready_at = {}
            for eid, ready_ms in ws_ready_at.items():
                if int(ready_ms or 0) > now_ms:
                    out.add(str(eid))
        return out

    def _active_blocked_gather_maps(self) -> set[str]:
        now_mono = time.monotonic()
        expired = [m for m, until in self._blocked_gather_maps_until.items() if until <= now_mono]
        for m in expired:
            self._blocked_gather_maps_until.pop(m, None)
        return set(self._blocked_gather_maps_until.keys())

    def _mark_gather_map_blocked(self, map_id: str) -> None:
        if not map_id:
            return
        cd_s = max(30, int(getattr(self.config.economy, "fallback_gather_map_cooldown_s", 120)))
        self._blocked_gather_maps_until[str(map_id)] = time.monotonic() + float(cd_s)

    def _pick_live_resource_node(
        self,
        char: dict[str, Any],
        world: Optional[dict[str, Any]],
        resource_id: str,
        preferred_entity_id: Optional[str] = None,
    ) -> Optional[tuple[str, dict[str, int]]]:
        """Pick an available live resource node on current map respecting WS push & local cooldowns."""
        if not isinstance(world, dict):
            return None
        char_id = str(char.get("id") or "")
        cur_map = str(char.get("currentMapId") or "")
        pos = char.get("position") or {"x": 12, "y": 12}
        px, py = int(pos.get("x", 12)), int(pos.get("y", 12))
        now = time.time()
        now_ms = int(now * 1000)
        ws_ready_at = self.client.get_latest_map_resources(char_id, cur_map) if char_id and cur_map else {}
        candidates: list[tuple[int, int, str, dict[str, int]]] = []
        for ent in world.get("adventureEntities") or []:
            if ent.get("kind") != "resource":
                continue
            if ent.get("available") is False:
                continue
            eid = str(ent.get("id") or "")
            if not eid or "x" not in ent or "y" not in ent:
                continue
            avail_at = max(int(ent.get("availableAt") or 0), int(ws_ready_at.get(eid) or 0))
            if avail_at and avail_at > now_ms:
                continue
            if now < float(self._node_cooldown_until.get(eid, 0)):
                continue
            spec = self._resource_spec_for_entity(cur_map, ent)
            if not spec or str(spec.get("resourceId") or "") != str(resource_id):
                continue
            dist = abs(int(ent["x"]) - px) + abs(int(ent["y"]) - py)
            pref_rank = 0 if (preferred_entity_id and eid == preferred_entity_id) else 1
            candidates.append((pref_rank, dist, eid, {"x": int(ent["x"]), "y": int(ent["y"])}))
        if not candidates:
            return None
        candidates.sort(key=lambda t: (t[0], t[1]))
        _, _, eid, epos = candidates[0]
        return eid, epos

    def _claim_ready_achievements(self, char_id: str, char: dict[str, Any]) -> list[str]:
        claimed: list[str] = []
        ready_ids: list[str] = []
        seen: set[str] = set()
        for entry in char.get("achievementProgress") or []:
            if not isinstance(entry, (list, tuple)) or len(entry) < 2:
                continue
            aid = str(entry[0])
            status = str(entry[1]).lower()
            if status == "ready" and aid and aid not in seen:
                seen.add(aid)
                ready_ids.append(aid)
        for entry in char.get("achievements") or []:
            if not isinstance(entry, dict):
                continue
            aid = str(entry.get("id") or "")
            status = str(entry.get("status") or "").lower()
            if status == "ready" and aid and aid not in seen:
                seen.add(aid)
                ready_ids.append(aid)
        cat_achs = (self.catalog.raw.get("achievements") or {}) if isinstance(getattr(self.catalog, "raw", None), dict) else {}
        skipped_409 = {str(x) for x in (self.state.data.get("achievement_409_ids") or [])}
        for aid in ready_ids:
            if aid in skipped_409:
                continue
            self.scheduler.sleep_human()
            try:
                res = self.client.claim_achievement(char_id, aid)
                claimed.append(aid)
                self.state.update(
                    achievements_claimed=int(self.state.data.get("achievements_claimed", 0)) + 1
                )
                cat_rew = (cat_achs.get(aid) or {}).get("rewards") or {}
                res_rew = (res.get("rewards") if isinstance(res, dict) and isinstance(res.get("rewards"), dict) else None) or cat_rew
                self.logger.emit(
                    "achievement_claimed",
                    char_id=char_id,
                    achievement_id=aid,
                    reward_gold=int(res_rew.get("gold") or 0),
                    reward_xp=int(res_rew.get("xp") or 0),
                )
            except ApiHttpError as exc:
                if exc.status == 409:
                    skipped_409.add(aid)
                    self.state.update(achievement_409_ids=sorted(skipped_409))
                    self._save_active_char_state()
                    try:
                        self.account_state.update(achievements_claimed_account_wide=True)
                    except Exception:
                        pass
                    self.logger.emit(
                        "achievement_already_claimed", level="INFO", char_id=char_id,
                        achievement_id=aid,
                    )
                    continue
                self.logger.emit(
                    "achievement_claim_failed", level="WARN", char_id=char_id,
                    achievement_id=aid, status=exc.status, error=str(exc)[:200],
                )
            except Exception as exc:
                self.logger.emit(
                    "achievement_claim_failed", level="WARN", char_id=char_id,
                    achievement_id=aid, error=str(exc)[:200],
                )
        return claimed

    def _maybe_opportunistic_gather(
        self, char: dict[str, Any], world: Optional[dict[str, Any]], *, ignore_cooldown: bool = False
    ) -> Optional[ActionPlan]:
        """Gather an available resource node within a few tiles of the current position."""
        eco = self.config.economy
        if not bool(eco.gather_opportunistic_enabled) or not isinstance(world, dict):
            return None
        now = time.time()
        last = float(self.state.data.get("last_opportunistic_gather_at") or 0)
        if not ignore_cooldown and 0 <= (now - last) < float(eco.gather_opportunistic_cooldown_s):
            return None
        char_id = str(char.get("id") or "")
        cur_map = str(char.get("currentMapId") or "")
        pos = char.get("position") or {}
        if "x" not in pos or "y" not in pos:
            return None
        px, py = int(pos["x"]), int(pos["y"])
        now_ms = int(now * 1000)
        ws_ready_at = self.client.get_latest_map_resources(char_id, cur_map) if char_id and cur_map else {}
        used, cap = self._bag_used_and_cap(char)
        stacks: dict[str, int] = {}
        for item in char.get("inventory") or []:
            if item.get("equipped"):
                continue
            def_id = str(item.get("definitionId") or item.get("itemId") or "")
            qty = item.get("quantity")
            stacks[def_id] = stacks.get(def_id, 0) + int(qty if qty is not None else 1)
        prio_list = [str(r) for r in (eco.gather_opportunistic_priority or [])]
        prio_rank = {r: idx for idx, r in enumerate(prio_list)}
        need_meals = dungeon_rules.count_items(char.get("inventory"), dungeon_rules.HP_MEAL_IDS) < int(getattr(eco, "dungeon_min_hp_meals", 14) or 14)
        best: Optional[tuple[int, int, int, dict[str, Any], dict[str, Any]]] = None
        for ent in world.get("adventureEntities") or []:
            if ent.get("kind") != "resource":
                continue
            if ent.get("available") is False:
                continue
            eid = str(ent.get("id") or "")
            avail_at = max(int(ent.get("availableAt") or 0), int(ws_ready_at.get(eid) or 0))
            if avail_at and avail_at > now_ms:
                continue
            if now < float(self._node_cooldown_until.get(eid, 0)):
                continue
            if "x" not in ent or "y" not in ent:
                continue
            spec = self._resource_spec_for_entity(cur_map, ent)
            if not spec:
                continue
            rid = str(spec.get("resourceId") or "")
            if rid not in prio_rank:
                continue
            prof_id = str(spec.get("professionId") or "")
            prof_lv = self.catalog.profession_level(char, prof_id)
            req_level = int(spec.get("requiredLevel") or 1)
            if prof_lv < req_level:
                continue
            have_stack = stacks.get(rid, 0)
            if have_stack >= 990:
                continue
            if have_stack <= 0 and used >= cap:
                continue
            dist = abs(int(ent["x"]) - px) + abs(int(ent["y"]) - py)
            if dist > int(eco.gather_opportunistic_radius):
                continue
            # Prefer silverfin when prepping meals, and boost low-level (<5) gathering professions
            urgency = 0 if (need_meals and rid == "silverfin") else (1 if prof_lv < 5 else 2)
            key = (urgency, prio_rank[rid], dist)
            if best is None or key < (best[0], best[1], best[2]):
                best = (urgency, prio_rank[rid], dist, ent, spec)
        if not best:
            return None
        _urg, _pr, dist, ent, spec = best
        return ActionPlan(
            kind="gather",
            target_map_id=cur_map,
            entity_id=str(ent["id"]),
            entity_pos={"x": int(ent["x"]), "y": int(ent["y"])},
            adjacent=True,
            resource_id=str(spec.get("resourceId") or ""),
            reason=f"Opportunistic gather {spec.get('resourceId')} ({dist} tiles)",
        )

    # --- Phase 1F: Dungeon & Boss (Rootglass solo; AV/CS party-gated) ---------

    def _dungeon_defs(self) -> dict[str, Any]:
        raw = getattr(self.catalog, "raw", {}) or {}
        return raw.get("dungeons") or {}

    def _find_dungeon_by_map(self, map_id: str) -> tuple[Optional[str], Optional[dict[str, Any]]]:
        for did, cfg in self._dungeon_defs().items():
            if map_id in (cfg.get("rooms") or []):
                return did, cfg
        return None, None

    def _find_dungeon_by_entrance(self, map_id: str) -> tuple[Optional[str], Optional[dict[str, Any]]]:
        for did, cfg in self._dungeon_defs().items():
            if cfg.get("entranceMap") == map_id:
                return did, cfg
        return None, None

    @staticmethod
    def _quest_status(char: dict[str, Any], quest_id: str) -> str:
        for entry in char.get("questProgress") or []:
            if isinstance(entry, (list, tuple)) and len(entry) >= 2 and str(entry[0]) == quest_id:
                return str(entry[1]).lower()
        return "missing"

    @staticmethod
    def _char_max_hp(char: dict[str, Any]) -> int:
        return int(char.get("maxHp") or (char.get("derivedStats") or {}).get("maxHp") or 0)

    def _session_remaining_seconds(self, now_ts: Optional[float] = None) -> float:
        sched = self.config.schedule
        ts = time.time() if now_ts is None else now_ts
        rem_session_s = float(getattr(sched, "max_session_minutes", 30)) * 60.0
        st = getattr(self.scheduler, "state", None)
        if st is not None:
            started = float(getattr(st, "session_started_at", 0.0) or 0.0)
            target_dur = float(getattr(st, "session_target_duration_s", 0.0) or 0.0)
            if started > 0.0 and target_dur > 0.0:
                rem_session_s = max(0.0, (started + target_dur) - ts)
        try:
            window_s = self.scheduler.active_window_remaining_seconds(now_ts=ts)
            return min(window_s, rem_session_s)
        except Exception:
            return rem_session_s

    def _dungeon_gate(
        self, char: dict[str, Any], dungeon_id: str, cfg: dict[str, Any],
        *, session_remaining_s: Optional[float] = None,
    ) -> tuple[bool, str, bool]:
        expedition = str(cfg.get("expeditionQuest") or "")
        first_story = self._quest_status(char, expedition) != "complete" if expedition else True
        key_price: Optional[float] = None
        if not first_story:
            keys = cfg.get("keys") or []
            normal_key = keys[1] if len(keys) > 1 else (keys[0] if keys else "")
            if normal_key:
                prices = self._price_cached(char["id"], normal_key)
                if prices is None:
                    return False, "key_price_unavailable", first_story
                key_price = craft_rules.market_unit_price(prices)
        if session_remaining_s is None:
            session_remaining_s = self._session_remaining_seconds()
        bumps = dict(self.state.data.get("dungeon_fail_level_bump") or {})
        level_bump = max(0, int(bumps.get(dungeon_id) or 0))
        ok, reason = dungeon_rules.dungeon_can_enter(
            cfg, char, self.config.economy, first_story=first_story, party_size=1,
            session_remaining_s=session_remaining_s, key_price=key_price,
            estimated_run_gold=int(cfg.get("estimatedRunGold") or 180),
            level_bump=level_bump,
        )
        return ok, reason, first_story

    def _dungeon_room_priority_types(self, map_id: str) -> list[str]:
        mdef = self.catalog.maps.get(map_id) or {}
        entities = mdef.get("entities") or mdef.get("encounters") or []
        enc = next((e for e in entities if e.get("kind") == "encounter" and e.get("id")), None)
        if not enc:
            return []
        return dungeon_rules.target_priority_order(list(enc.get("dungeonEncounterTypes") or []))

    def _all_dungeon_key_defs(self) -> set[str]:
        keys: set[str] = set()
        for cfg in (self._dungeon_defs() or {}).values():
            if isinstance(cfg, dict):
                for k in cfg.get("keys") or []:
                    ks = str(k or "").strip()
                    if ks:
                        keys.add(ks)
        return keys

    def _is_dungeon_key_def(self, def_id: str, item_def: Optional[dict[str, Any]] = None) -> bool:
        did = str(def_id or "").strip()
        if not did:
            return False
        idef = item_def if isinstance(item_def, dict) else (self.catalog.items.get(did) or {})
        if market_rules.is_key_item(did, idef):
            return True
        if did in self._all_dungeon_key_defs():
            return True
        dlow = did.lower()
        if dlow.startswith(("rootglass_", "amberheart_", "crownless_")) and "key" in dlow:
            return True
        return False

    @staticmethod
    def _is_bank_too_far_error(exc: Exception) -> bool:
        code_up = str(getattr(exc, "code", "") or "").upper()
        body_up = str(getattr(exc, "body", "") or "").upper()
        msg_up = str(exc).upper()
        return "BANK_TOO_FAR" in code_up or "BANK_TOO_FAR" in body_up or "BANK_TOO_FAR" in msg_up

    @staticmethod
    def _is_quest_key_owned_error(exc: Exception) -> bool:
        code_up = str(getattr(exc, "code", "") or "").upper()
        body_up = str(getattr(exc, "body", "") or "").upper()
        msg_up = str(exc).upper()
        return (
            "QUEST_KEY_OWNED" in code_up
            or "QUEST_KEY_OWNED" in body_up
            or "QUEST_KEY_OWNED" in msg_up
            or "ALREADY HAVE A KEY FOR THIS DUNGEON" in msg_up
        )

    def _bank_service_info(self) -> tuple[Optional[str], Optional[dict[str, int]]]:
        hub = str(self.config.economy.town_hub_map)
        svc = self.catalog.find_service("dawnglass-bank", preferred_maps=[hub])
        if (
            svc
            and svc[0]
            and isinstance(svc[1].get("approach"), dict)
            and "x" in svc[1]["approach"]
            and "y" in svc[1]["approach"]
        ):
            return str(svc[0]), {"x": int(svc[1]["approach"]["x"]), "y": int(svc[1]["approach"]["y"])}
        return None, None

    def _is_at_bank(self, char: dict[str, Any]) -> bool:
        bank_map, bank_approach = self._bank_service_info()
        if not bank_map or not bank_approach:
            return False
        if str(char.get("currentMapId") or "") != bank_map:
            return False
        cpos = char.get("position") or {}
        if "x" not in cpos or "y" not in cpos:
            return False
        return max(abs(int(cpos["x"]) - int(bank_approach["x"])), abs(int(cpos["y"]) - int(bank_approach["y"]))) <= 1

    def _update_bank_snapshot(self, bank: Any) -> list[dict[str, Any]]:
        """Cache latest Account Bank items & persist known Bank dungeon key defs."""
        if isinstance(bank, dict):
            if bank.get("gold") is not None:
                try:
                    self.account_state.update(bank_gold_snapshot=int(bank["gold"]))
                except Exception:
                    pass
            try:
                bcap = int(bank.get("capacity") or 0)
                if bcap > 0:
                    self._bank_capacity_cache = bcap
            except Exception:
                pass
        items = dungeon_rules.extract_bank_items(bank)
        self._bank_items_cache = list(items)
        self._bank_items_cache_at = time.time()
        self._bank_probe_far_until = 0.0
        found_keys: set[str] = set()
        for it in items:
            if it.get("equipped"):
                continue
            did = dungeon_rules.item_def_id(it)
            qty = it.get("quantity")
            q = 1 if qty is None else int(qty)
            if did and q > 0 and self._is_dungeon_key_def(did):
                found_keys.add(did)
        try:
            prev = list(self.account_state.data.get("bank_key_defs") or [])
            new_keys = sorted(found_keys)
            if prev != new_keys:
                self.account_state.update(bank_key_defs=new_keys)
        except Exception:
            pass
        return items

    def _dungeon_key_status(
        self,
        char: dict[str, Any],
        dungeon_id: str,
        keys: tuple[str, ...],
        *,
        probe_bank: bool = False,
    ) -> tuple[bool, bool, Optional[dict[str, Any]]]:
        """Shared key check across inventory AND shared Account Bank.

        Returns `(has_in_inventory, has_in_bank, bank_key_match)`.
        - If inventory already holds a matching key, returns `(True, False, None)` without touching Bank.
        - Otherwise checks in-memory Bank snapshot, optional live `get_bank` probe (gracefully handling
          `422 BANK_TOO_FAR` and unauthenticated offline tests), persisted `bank_key_defs`, and pending
          `QUEST_KEY_OWNED` Bank-withdraw marker.
        """
        in_inv = dungeon_rules.count_items(char.get("inventory"), keys) > 0
        if in_inv:
            self._dungeon_bank_withdraw_pending.pop(dungeon_id, None)
            self._dungeon_key_owned_pending_bank_check.pop(dungeon_id, None)
            self._dungeon_key_owned_recheck_until.pop(dungeon_id, None)
            return True, False, None

        if self._bank_items_cache is not None:
            match = dungeon_rules.find_bank_key_item(self._bank_items_cache, keys)
            if match is not None:
                return False, True, match

        if probe_bank and (self._bank_items_cache is None or self._is_at_bank(char)):
            char_id = str(char.get("id") or "")
            if char_id and (self._is_at_bank(char) or time.time() >= float(self._bank_probe_far_until or 0.0)):
                try:
                    bank = self.client.get_bank(char_id)
                    if isinstance(bank, dict) and bank.get("items") is not None:
                        items = self._update_bank_snapshot(bank)
                        match = dungeon_rules.find_bank_key_item(items, keys)
                        if match is not None:
                            return False, True, match
                        return False, False, None
                except Exception as exc:
                    if self._is_bank_too_far_error(exc):
                        self._bank_probe_far_until = time.time() + 120.0
                        if self._bank_items_cache is None:
                            self._dungeon_bank_withdraw_pending[dungeon_id] = True

        persisted_keys = {str(k) for k in (self.account_state.data.get("bank_key_defs") or []) if str(k)}
        for k in keys:
            if k in persisted_keys:
                return False, True, {"item_id": "", "definition_id": k, "quantity": 1}

        if self._dungeon_bank_withdraw_pending.get(dungeon_id):
            return False, True, None

        return False, False, None

    def _withdraw_dungeon_key_from_bank(
        self,
        char: dict[str, Any],
        char_id: str,
        dungeon_id: str,
        keys: tuple[str, ...],
        *,
        already_at_bank: bool = False,
    ) -> tuple[dict[str, Any], bool, str]:
        """Withdraw 1 matching dungeon key from Account Bank into character inventory."""
        if dungeon_rules.count_items(char.get("inventory"), keys) > 0:
            self._dungeon_bank_withdraw_pending.pop(dungeon_id, None)
            self._dungeon_key_owned_pending_bank_check.pop(dungeon_id, None)
            return char, True, "already_in_inventory"

        bank_map, bank_approach = self._bank_service_info()
        if not already_at_bank and not self._is_at_bank(char):
            if not bank_map or not bank_approach:
                return char, False, "bank_service_missing"
            try:
                if str(char.get("currentMapId") or "") != bank_map:
                    char = self._travel_to_hub_and_refresh(char, bank_map)
                    self._persist_char_state(char)
                if str(char.get("currentMapId") or "") != bank_map:
                    raise RuntimeError(f"Not on bank map {bank_map} (current={char.get('currentMapId')})")
                mdef_bank = self.catalog.maps.get(bank_map) or {}
                self.client.move_to_position(
                    char_id,
                    bank_approach,
                    current_pos=char.get("position"),
                    map_width=int(mdef_bank.get("width", 24)),
                    map_height=int(mdef_bank.get("height", 24)),
                    blocked_positions=self._map_blocked_positions(bank_map),
                    blocked_edges=self.catalog.map_blocked_edges(bank_map),
                )
                self.scheduler.sleep_human()
            except Exception as exc:
                self.logger.emit(
                    "dungeon_key_withdraw_failed", level="WARN",
                    char_id=char_id, dungeon=dungeon_id, reason="bank_move_failed",
                    error=str(exc)[:200],
                )
                return char, False, "bank_move_failed"

        try:
            bank = self.client.get_bank(char_id)
        except Exception as exc:
            self.logger.emit(
                "dungeon_key_withdraw_failed", level="WARN",
                char_id=char_id, dungeon=dungeon_id, reason="get_bank_failed",
                error=str(exc)[:200],
            )
            return char, False, "get_bank_failed"

        if not isinstance(bank, dict):
            self._dungeon_bank_withdraw_pending.pop(dungeon_id, None)
            return char, False, "invalid_bank_response"

        items = self._update_bank_snapshot(bank)
        self._dungeon_bank_withdraw_pending.pop(dungeon_id, None)
        match = dungeon_rules.find_bank_key_item(items, keys)
        if not match or not match.get("item_id"):
            if self._dungeon_key_owned_pending_bank_check.pop(dungeon_id, False):
                self._dungeon_key_owned_recheck_until[dungeon_id] = int(time.time()) + 300
            self.logger.emit(
                "dungeon_key_not_found_in_bank",
                char_id=char_id, dungeon=dungeon_id, keys=list(keys),
            )
            return char, False, "not_in_bank"

        # Ensure at least 1 free bag slot before withdrawing the key
        used_bag, cap_bag = self._bag_used_and_cap(char)
        if used_bag >= cap_bag:
            try:
                q_res = market_rules.active_quest_reserved_defs(
                    char.get("questProgress"), self.catalog.quests, self.catalog.recipes
                )
                craft_res = self._self_supply_craft_reserved_defs(char, quest_reserved=q_res)
                moved_ov, _ = self._free_bag_slots_to_bank(
                    char,
                    char_id,
                    target_free_slots=1,
                    already_at_bank=True,
                    craft_reserved_defs=craft_res,
                )
                if moved_ov > 0:
                    char = self._hydrate_char(self.client.get_character(char_id))
                    self._persist_char_state(char)
            except Exception as exc:
                self.logger.emit(
                    "dungeon_key_withdraw_bag_prep_failed", level="WARN",
                    char_id=char_id, dungeon=dungeon_id, error=str(exc)[:200],
                )

        self.scheduler.sleep_human()
        try:
            res = self.client.bank_move_item(char_id, str(match["item_id"]), "withdraw", 1)
        except Exception as exc:
            self.logger.emit(
                "dungeon_key_withdraw_failed", level="WARN",
                char_id=char_id, dungeon=dungeon_id,
                item_id=match["item_id"], def_id=match["definition_id"],
                error=str(exc)[:200],
            )
            return char, False, "withdraw_api_failed"

        if isinstance(res, dict) and isinstance(res.get("bank"), dict):
            self._update_bank_snapshot(res["bank"])
        else:
            # Remove/decrement the withdrawn key from cached Bank snapshot
            updated_cache: list[dict[str, Any]] = []
            decremented = False
            for bi in list(self._bank_items_cache or []):
                if not decremented and dungeon_rules.item_instance_id(bi) == str(match["item_id"]):
                    raw_q = bi.get("quantity")
                    rem_q = (1 if raw_q is None else int(raw_q)) - 1
                    decremented = True
                    if rem_q > 0:
                        nbi = dict(bi)
                        nbi["quantity"] = rem_q
                        updated_cache.append(nbi)
                else:
                    updated_cache.append(bi)
            self._update_bank_snapshot({"items": updated_cache})

        refreshed_char: Optional[dict[str, Any]] = None
        if isinstance(res, dict) and isinstance(res.get("character"), dict) and res["character"].get("inventory") is not None:
            refreshed_char = self._hydrate_char(res["character"])
        else:
            try:
                refreshed_char = self._hydrate_char(self.client.get_character(char_id))
            except Exception:
                refreshed_char = None
        if refreshed_char is not None:
            char = refreshed_char
            self._persist_char_state(char)

        has_now = dungeon_rules.count_items(char.get("inventory"), keys) > 0
        self._dungeon_key_owned_pending_bank_check.pop(dungeon_id, None)
        self._dungeon_key_owned_recheck_until.pop(dungeon_id, None)
        self.state.update(dungeon_key_recover_cooldown_until=0)
        self.logger.emit(
            "dungeon_key_withdrawn_from_bank",
            char_id=char_id,
            dungeon=dungeon_id,
            item_id=match["item_id"],
            def_id=match["definition_id"],
            quantity=1,
            in_inventory=has_now,
        )
        return char, has_now, ("withdrawn" if has_now else "withdraw_not_reflected")

    def _emit_quest_key_owned_throttled(self, char_id: str, dungeon_id: str, error: str) -> bool:
        """Log WARN once per 30m per (char, dungeon) when server reports QUEST_KEY_OWNED."""
        key = (str(char_id), str(dungeon_id))
        now_mono = time.monotonic()
        prev = self._dungeon_key_owned_warn_at.get(key)
        if prev is not None and (now_mono - prev) < 1800.0:
            return True
        self._dungeon_key_owned_warn_at[key] = now_mono
        self.logger.emit(
            "dungeon_key_owned_detected",
            level="WARN",
            char_id=str(char_id),
            dungeon=str(dungeon_id),
            error=str(error)[:200],
        )
        return False

    def _handle_quest_key_owned(
        self,
        char: dict[str, Any],
        char_id: str,
        dungeon_id: str,
        keys: tuple[str, ...],
        exc: Exception,
    ) -> tuple[dict[str, Any], bool, str]:
        """Recover cleanly from 422 QUEST_KEY_OWNED without setting 30m recover cooldown.

        Refreshes character inventory first; if key is not in pack, triggers Bank check/withdraw.
        """
        self._emit_quest_key_owned_throttled(char_id, dungeon_id, str(exc))
        # Explicitly do NOT impose 30-minute recover_key cooldown on QUEST_KEY_OWNED
        if int(self.state.data.get("dungeon_key_recover_cooldown_until") or 0) > 0:
            self.state.update(dungeon_key_recover_cooldown_until=0)
        try:
            refreshed = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(refreshed)
            char = refreshed
        except Exception:
            pass
        if dungeon_rules.count_items(char.get("inventory"), keys) > 0:
            self._dungeon_bank_withdraw_pending.pop(dungeon_id, None)
            self._dungeon_key_owned_pending_bank_check.pop(dungeon_id, None)
            self._dungeon_key_owned_recheck_until.pop(dungeon_id, None)
            return char, True, "already_in_inventory"

        # Key is not in inventory -> invalidate Bank cache & check/withdraw from Bank
        self._bank_items_cache = None
        self._bank_probe_far_until = 0.0
        self._dungeon_key_owned_pending_bank_check[dungeon_id] = True
        if self._is_at_bank(char):
            return self._withdraw_dungeon_key_from_bank(
                char, char_id, dungeon_id, keys, already_at_bank=True
            )
        # Try a quick Bank read in case server/mock allows it, otherwise schedule travel to Bank
        try:
            bank = self.client.get_bank(char_id)
            if isinstance(bank, dict) and bank.get("items") is not None:
                items = self._update_bank_snapshot(bank)
                match = dungeon_rules.find_bank_key_item(items, keys)
                if match is not None:
                    self._dungeon_bank_withdraw_pending[dungeon_id] = True
                    return char, False, "check_bank_for_key"
                self._dungeon_bank_withdraw_pending.pop(dungeon_id, None)
                self._dungeon_key_owned_pending_bank_check.pop(dungeon_id, None)
                self._dungeon_key_owned_recheck_until[dungeon_id] = int(time.time()) + 300
                return char, False, "key_not_found_anywhere"
        except Exception as bank_exc:
            if self._is_bank_too_far_error(bank_exc):
                self._bank_probe_far_until = time.time() + 120.0
                self._dungeon_bank_withdraw_pending[dungeon_id] = True
                return char, False, "check_bank_for_key"
        self._dungeon_bank_withdraw_pending[dungeon_id] = True
        return char, False, "check_bank_for_key"

    def _choose_dungeon_element(
        self,
        dungeon_id: str,
        cfg: dict[str, Any],
        char: dict[str, Any],
        *,
        fallback_element: str = "air",
    ) -> str:
        """Choose best mono-element for a dungeon based on actual spell ranks, gear, and boss mechanics."""
        return dungeon_rules.choose_dungeon_element(
            dungeon_id,
            cfg,
            char,
            fallback_element=fallback_element,
        )

    def _compute_dungeon_min_vitality_points(self, char: dict[str, Any]) -> int:
        """Compute vitality attribute points needed to satisfy Rootglass Max HP target via +2 HP/vit."""
        eco = self.config.economy
        if not bool(getattr(eco, "enable_dungeon_farm", True)):
            return 0
        level = int(char.get("level") or 1)
        if level < 14:
            return 0
        rg = (self._dungeon_defs() or {}).get("rootglass") or {}
        target_max_hp = self._dungeon_target_max_hp(char, rg)
        if target_max_hp <= 0:
            return 0
        expedition = str(rg.get("expeditionQuest") or "")
        qkey = str(rg.get("questKey") or "")
        keys = tuple(str(k) for k in (rg.get("keys") or []) if str(k))
        in_inv, in_bank, _ = self._dungeon_key_status(char, "rootglass", keys)
        has_key = in_inv or in_bank
        exp_st = self._quest_status(char, expedition) if expedition else "missing"
        key_done = bool(qkey and self._quest_status(char, qkey) == "complete")
        in_rg = str(char.get("currentMapId") or "") in (rg.get("rooms") or [])
        if not (in_rg or has_key or key_done or exp_st in ("active", "available")):
            return 0
        cur_max_hp = self._char_max_hp(char)
        if cur_max_hp <= 0:
            return 0
        cur_vit = int((char.get("attributes") or {}).get("vitality") or 0)
        # DawnGlass exact bundle rule: maxHp = base_hp + gear_vit*2 + attr_vit*2
        base_without_attr_vit = cur_max_hp - (cur_vit * 2)
        deficit_hp = target_max_hp - base_without_attr_vit
        if deficit_hp <= 0:
            return 0
        return max(0, int(math.ceil(deficit_hp / 2.0)))

    def _is_dungeon_hp_prep_active(self, char: dict[str, Any]) -> bool:
        """Return True when character is eligible and actively preparing to enter a solo dungeon."""
        eco = self.config.economy
        if not bool(getattr(eco, "enable_dungeon_farm", True)):
            return False
        cur_map = str(char.get("currentMapId") or "")
        if self._find_dungeon_by_map(cur_map)[0]:
            return False
        defs = self._dungeon_defs() or {}
        if not defs:
            return False
        now = int(time.time())
        cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
        bumps = dict(self.state.data.get("dungeon_fail_level_bump") or {})
        level = int(char.get("level") or 1)
        max_hp = self._char_max_hp(char)
        for did, cfg in defs.items():
            if not isinstance(cfg, dict) or not bool(cfg.get("soloAllowed", False)):
                continue
            if now < int(cooldowns.get(did) or 0):
                continue
            expedition = str(cfg.get("expeditionQuest") or "")
            qkey = str(cfg.get("questKey") or "")
            keys = tuple(str(k) for k in (cfg.get("keys") or []) if str(k))
            in_inv, in_bank, _ = self._dungeon_key_status(char, did, keys)
            has_key = in_inv or in_bank
            exp_st = self._quest_status(char, expedition) if expedition else "missing"
            key_done = bool(qkey and self._quest_status(char, qkey) == "complete")
            first_story = (exp_st != "complete") if expedition else True
            if first_story:
                if not (has_key or key_done or exp_st in ("active", "available")):
                    continue
            else:
                if not (bool(getattr(eco, "dungeon_allow_rootglass_repeat", False)) and did == "rootglass" and has_key):
                    continue
            base_min = int(cfg.get("soloStoryMinLevel") or 14) if first_story else int(cfg.get("soloMinLevel") or 15)
            level_bump = max(0, int(bumps.get(did) or 0))
            if level < base_min + level_bump:
                continue
            min_max_hp = int(cfg.get("minMaxHp") or 0)
            if min_max_hp > 0 and max_hp < min_max_hp:
                continue
            return True
        return False

    def _plan_dungeon_prep_action(
        self,
        char: dict[str, Any],
        world: Optional[dict[str, Any]] = None,
        *,
        blacklisted_keys: Optional[set[str]] = None,
        exclude_ids: Optional[set[str]] = None,
        consecutive_losses: int = 0,
        blocked_targets: Optional[set[tuple[str, str]]] = None,
    ) -> Optional[ActionPlan]:
        """When Rootglass is ready except for HP meals, proactively gather/hunt/cook silverfin_chowder."""
        eco = self.config.economy
        if not bool(getattr(eco, "enable_dungeon_farm", True)) or not bool(getattr(eco, "enable_dungeon_prep_self_supply", True)):
            return None
        rg = (self._dungeon_defs() or {}).get("rootglass") or {}
        if not rg or not bool(rg.get("soloAllowed", False)):
            return None
        cur_map = str(char.get("currentMapId") or "")
        if self._find_dungeon_by_map(cur_map)[0]:
            return None
        now = int(time.time())
        cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
        if now < int(cooldowns.get("rootglass") or 0):
            return None
        level = int(char.get("level") or 1)
        if level < int(rg.get("soloStoryMinLevel") or 14):
            return None
        expedition = str(rg.get("expeditionQuest") or "")
        qkey = str(rg.get("questKey") or "")
        keys = tuple(str(k) for k in (rg.get("keys") or []) if str(k))
        in_inv, in_bank, _ = self._dungeon_key_status(char, "rootglass", keys)
        has_key = in_inv or in_bank
        exp_st = self._quest_status(char, expedition) if expedition else "missing"
        key_done = bool(qkey and self._quest_status(char, qkey) == "complete")
        if exp_st == "complete" and not has_key:
            return None
        if not (has_key or key_done or exp_st in ("active", "available")):
            return None
        min_max_hp = int(rg.get("minMaxHp") or 0)
        if min_max_hp > 0 and self._char_max_hp(char) < min_max_hp:
            return None
        need_meals = int(getattr(eco, "dungeon_min_hp_meals", 14) or 14)
        cur_meals = dungeon_rules.count_items(char.get("inventory"), dungeon_rules.HP_MEAL_IDS)
        if cur_meals >= need_meals:
            return None
        missing = need_meals - cur_meals
        counts = self.strategy._inventory_counts(char)
        sf_have = int(counts.get("silverfin", 0))
        dm_have = int(counts.get("dewcap_milk", 0))
        craftable_now = min(sf_have // 2, dm_have)
        # Craft chowder at Hunter-Fisher workshop once we can cover the deficit (or >=3 bowls / already in hub)
        if craftable_now >= missing or (craftable_now >= 3) or (craftable_now >= 1 and cur_map == str(eco.town_hub_map)):
            ws = self.catalog.workshop_for_profession("hunter_fisher")
            ws_map = ws[0] if ws else str(eco.town_hub_map)
            ws_id = str(ws[1].get("id") or "hunter-fisher-workshop") if ws else "hunter-fisher-workshop"
            qty_cook = min(craftable_now, max(missing, 1), int(getattr(eco, "craft_max_batch_consumable", 10)))
            return ActionPlan(
                kind="quest_craft",
                target_map_id=ws_map,
                recipe_id="silverfin_chowder",
                workshop_id=ws_id,
                craft_quantity=qty_cook,
                reason=f"Dungeon prep: cook {qty_cook}x silverfin_chowder ({cur_meals}/{need_meals} HP meals)",
            )
        # Gather silverfin first (prefer high-density MW-04 which also spawns dewcap!)
        if sf_have < missing * 2:
            # Check live silverfin on current map first
            live_sf = self._pick_live_resource_node(char, world, "silverfin")
            if live_sf is not None:
                eid, epos = live_sf
                return ActionPlan(
                    kind="gather",
                    target_map_id=cur_map,
                    entity_id=eid,
                    entity_pos=epos,
                    adjacent=True,
                    resource_id="silverfin",
                    reason=f"Dungeon prep: gather silverfin ({sf_have}/{missing * 2}) on {cur_map}",
                )
            sf_plan = self.strategy._plan_harvest_resource(
                char, "silverfin", None, cur_map,
                f"Dungeon prep: gather silverfin ({sf_have}/{missing * 2})",
                allowed_maps=["MW-04", "MW-13", "MW-05", "MW-06", "MW-03", "AH-02", "AH-01"],
            )
            if sf_plan is not None:
                return sf_plan
        # Otherwise hunt dewcap (Lv3, 48 HP, 60% dewcap_milk drop) on MW-04 / MW-02 / MW-01
        if dm_have < missing:
            drop_plan = self.strategy._plan_farm_drop_ingredient(
                char,
                "dewcap_milk",
                None,
                cur_map,
                "silverfin_chowder",
                dm_have,
                missing,
                blacklisted_keys=blacklisted_keys,
                exclude_ids=exclude_ids,
                consecutive_losses=consecutive_losses,
                blocked_targets=blocked_targets,
            )
            if drop_plan is not None:
                drop_plan.kind = "hunt"
                drop_plan.reason = f"Dungeon prep: hunt {drop_plan.monster_id} for dewcap_milk ({dm_have}/{missing}) on {drop_plan.target_map_id}"
                return drop_plan
        return None

    def _plan_dungeon_action(
        self, char: dict[str, Any], world: Optional[dict[str, Any]] = None
    ) -> Optional[ActionPlan]:
        eco = self.config.economy
        if not bool(eco.enable_dungeon_farm):
            return None
        defs = self._dungeon_defs()
        if not defs:
            return None
        cur_map = str(char.get("currentMapId") or "")
        did_in, cfg_in = self._find_dungeon_by_map(cur_map)
        if did_in and cfg_in:
            return ActionPlan(
                kind="dungeon_room",
                target_map_id=cur_map,
                reason=f"Clear dungeon room {cur_map} ({did_in})",
            )
        char_id = char["id"]
        now = int(time.time())
        cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
        target_did: Optional[str] = None
        target_cfg: Optional[dict[str, Any]] = None
        needs_accept_expedition = False
        # 1) Active expedition quest with incomplete clear objectives
        for did, cfg in defs.items():
            qid = str(cfg.get("expeditionQuest") or "")
            if qid and self._quest_status(char, qid) == "active":
                target_did, target_cfg = did, cfg
                break
        # 1b) Expedition quest is available to accept (strategy.plan_next_action skips clear quests)
        if target_did is None:
            for did, cfg in defs.items():
                if not bool(cfg.get("soloAllowed", False)):
                    continue
                qid = str(cfg.get("expeditionQuest") or "")
                qkey = str(cfg.get("questKey") or "")
                if not qid:
                    continue
                st = self._quest_status(char, qid)
                qdef = self.catalog.quests.get(qid) or {}
                reqs = qdef.get("requires") or []
                reqs_done = bool(reqs) and all(self._quest_status(char, str(r)) == "complete" for r in reqs)
                if st == "available" or (st == "missing" and qkey and self._quest_status(char, qkey) == "complete" and reqs_done):
                    target_did, target_cfg = did, cfg
                    needs_accept_expedition = True
                    break
        # 2) Repeat farm rootglass after story complete (key ROI gated inside _dungeon_gate)
        if target_did is None and bool(eco.dungeon_allow_rootglass_repeat):
            rg = defs.get("rootglass")
            if rg:
                exp = str(rg.get("expeditionQuest") or "")
                if exp and self._quest_status(char, exp) == "complete":
                    target_did, target_cfg = "rootglass", rg
        if target_did is None or target_cfg is None:
            return None
        if now < int(cooldowns.get(target_did) or 0):
            return None
        keys = tuple(str(k) for k in (target_cfg.get("keys") or []) if str(k))
        expedition_qid = str(target_cfg.get("expeditionQuest") or "")
        is_first_story = self._quest_status(char, expedition_qid) != "complete" if expedition_qid else True
        in_inv, in_bank, _ = self._dungeon_key_status(char, target_did, keys, probe_bank=False)
        has_key = in_inv or in_bank
        # For repeat farming, do not call market price API or log gate blocks when holding 0 keys
        if not is_first_story and not has_key:
            return None
        ok, reason, first_story = self._dungeon_gate(char, target_did, target_cfg)
        if not ok:
            if reason == "hp_not_full" and now >= int(getattr(self, "_dungeon_fountain_heal_cooldown_until", 0) or 0):
                max_hp_full = self._char_max_hp(char)
                full_probe = dict(char, hp=max_hp_full)
                ok_if_full, _, _ = self._dungeon_gate(full_probe, target_did, target_cfg)
                quest_key = str(target_cfg.get("questKey") or "")
                can_proceed_after_heal = (
                    needs_accept_expedition
                    or has_key
                    or (first_story and bool(quest_key) and self._quest_status(char, quest_key) == "complete")
                )
                if ok_if_full and can_proceed_after_heal:
                    fountain_map = str((self.catalog.fountain or {}).get("mapId") or eco.town_hub_map)
                    cur_hp = int(char.get("hp") or 0)
                    return ActionPlan(
                        kind="dungeon_heal_fountain",
                        target_map_id=fountain_map,
                        reason=f"Dungeon prep: top up HP at Fountain for {target_did} ({cur_hp}/{max_hp_full})",
                    )
            last_reason = self.state.data.get("dungeon_last_gate_reason")
            if last_reason != reason:
                self.logger.emit("dungeon_gate_blocked", char_id=char_id, dungeon=target_did, reason=reason)
                self.state.update(dungeon_last_gate_reason=reason)
            return None
        if self.state.data.get("dungeon_last_gate_reason"):
            self.state.update(dungeon_last_gate_reason="")
        entrance = str(target_cfg.get("entranceMap") or "")
        npc_id = str(target_cfg.get("npcId") or "")
        if not entrance or entrance not in self.catalog.maps:
            return None
        mdef = self.catalog.maps.get(entrance) or {}
        npc_pos = None
        for npc in mdef.get("npcs") or []:
            if npc.get("id") == npc_id:
                npc_pos = npc.get("position")
                break
        if needs_accept_expedition and expedition_qid:
            return ActionPlan(
                kind="accept_quest",
                target_map_id=entrance,
                quest_id=expedition_qid,
                entity_id=npc_id or None,
                entity_pos=npc_pos,
                adjacent=True,
                reason=f"Accept {expedition_qid} before entering {target_did}",
            )
        # Key check across inventory + Bank, then recovery for first story run
        in_inv, in_bank, _ = self._dungeon_key_status(char, target_did, keys, probe_bank=True)
        if not in_inv and (in_bank or self._dungeon_bank_withdraw_pending.get(target_did)):
            bank_map, bank_approach = self._bank_service_info()
            if bank_map and bank_approach:
                return ActionPlan(
                    kind="dungeon_withdraw_key",
                    target_map_id=bank_map,
                    entity_id="dawnglass-bank",
                    entity_pos=bank_approach,
                    dungeon_id=target_did,
                    reason=f"Withdraw {target_did} key from Account Bank on {bank_map} before entering {target_did}",
                )
        if not in_inv and first_story:
            quest_key = str(target_cfg.get("questKey") or "")
            recover_cd = int(self.state.data.get("dungeon_key_recover_cooldown_until") or 0)
            owned_recheck_until = int(self._dungeon_key_owned_recheck_until.get(target_did) or 0)
            # Only recover if first_*_key is complete and boss room is not already cleared
            boss_cleared = False
            for q in (char.get("quests") or self.catalog.hydrate_quests(char.get("questProgress") or [])):
                if q.get("id") == expedition_qid:
                    objs = q.get("objectives") or []
                    if objs and int(objs[-1].get("current", 0)) >= int(objs[-1].get("quantity", 1)):
                        boss_cleared = True
                    break
            if (
                quest_key
                and self._quest_status(char, quest_key) == "complete"
                and not boss_cleared
                and now >= recover_cd
                and now >= owned_recheck_until
            ):
                cpos = char.get("position") or {}
                near_npc = (
                    cur_map == entrance
                    and isinstance(npc_pos, dict)
                    and "x" in cpos and "y" in cpos
                    and "x" in npc_pos and "y" in npc_pos
                    and max(abs(int(cpos["x"]) - int(npc_pos["x"])), abs(int(cpos["y"]) - int(npc_pos["y"]))) <= 1
                )
                if not near_npc:
                    return ActionPlan(
                        kind="dungeon_recover_key",
                        target_map_id=entrance,
                        quest_id=quest_key,
                        entity_id=npc_id or None,
                        entity_pos=npc_pos,
                        adjacent=True,
                        dungeon_id=target_did,
                        reason=f"Recover {quest_key} from {npc_id} on {entrance} before entering {target_did}",
                    )
                self.scheduler.sleep_human()
                try:
                    refreshed = self._hydrate_char(
                        self.client.quest_action(char_id, "recover_key", quest_key)
                    )
                    self._persist_char_state(refreshed)
                    char = refreshed
                    self.state.update(dungeon_key_recover_cooldown_until=0)
                    self.logger.emit("dungeon_initiate_key_recovered", char_id=char_id,
                                     dungeon=target_did, quest_id=quest_key)
                except Exception as exc:
                    if self._is_quest_key_owned_error(exc):
                        char, has_inv_now, owned_status = self._handle_quest_key_owned(
                            char, char_id, target_did, keys, exc
                        )
                        if not has_inv_now and owned_status == "check_bank_for_key":
                            bank_map, bank_approach = self._bank_service_info()
                            if bank_map and bank_approach:
                                return ActionPlan(
                                    kind="dungeon_withdraw_key",
                                    target_map_id=bank_map,
                                    entity_id="dawnglass-bank",
                                    entity_pos=bank_approach,
                                    dungeon_id=target_did,
                                    reason=f"QUEST_KEY_OWNED: check/withdraw {target_did} key from Account Bank on {bank_map}",
                                )
                    else:
                        self.state.update(dungeon_key_recover_cooldown_until=now + 1800)
                        self.logger.emit("dungeon_key_recover_failed", level="WARN",
                                         char_id=char_id, dungeon=target_did, error=str(exc)[:200])
                in_inv, _, _ = self._dungeon_key_status(char, target_did, keys, probe_bank=False)
        if not in_inv:
            return None
        return ActionPlan(
            kind="dungeon_enter",
            target_map_id=entrance,
            entity_id=npc_id or None,
            entity_pos=npc_pos,
            dungeon_id=target_did,
            reason=f"Enter {target_did} dungeon via {npc_id} on {entrance}",
        )

    def _eat_hp_meals_until(
        self, char_id: str, char: dict[str, Any], target_ratio: float, max_iter: int = 10
    ) -> tuple[dict[str, Any], int]:
        used = 0
        for _ in range(max_iter):
            max_hp = self._char_max_hp(char)
            hp = int(char.get("hp") or 0)
            if max_hp <= 0 or (hp / max_hp) >= target_ratio:
                break
            inv = char.get("inventory") or []
            inst = next(
                (
                    i for i in inv
                    if (str(i.get("definitionId") or i.get("itemId") or "") in dungeon_rules.HP_MEAL_IDS)
                    and int(i.get("quantity") if i.get("quantity") is not None else 1) > 0
                    and i.get("id")
                ),
                None,
            )
            if not inst:
                break
            self.scheduler.sleep_human()
            try:
                prev_hp = hp
                char = self._hydrate_char(self.client.use_consumable(char_id, str(inst["id"])))
                used += 1
                self._persist_char_state(char)
                new_hp = int(char.get("hp") or 0)
                self.logger.emit(
                    "consumable_used", char_id=char_id,
                    item_id=str(inst.get("definitionId") or ""), instance_id=str(inst["id"]),
                    reason="dungeon_heal",
                )
                if new_hp <= prev_hp:
                    break
            except Exception as exc:
                self.logger.emit("consumable_use_failed", level="WARN", char_id=char_id,
                                 item_id=str(inst.get("definitionId") or ""), error=str(exc)[:200])
                break
        return char, used

    def _execute_dungeon_enter(
        self, char: dict[str, Any], plan: ActionPlan, primary_elem: str, attrs: dict[str, int]
    ) -> dict[str, Any]:
        char_id = char["id"]
        cur_map = str(char.get("currentMapId") or "")
        if cur_map != plan.target_map_id:
            self.client.travel_to_map(
                char_id, cur_map, plan.target_map_id, self.catalog,
                current_pos=char.get("position"),
                on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
            )
            char = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(char)
        did, cfg = self._find_dungeon_by_entrance(plan.target_map_id)
        if not did or not cfg:
            return {"action": "dungeon_enter", "dungeon": did, "status": "unknown_dungeon", "battle_fought": False}
        # V2.7: Never call enter_dungeon while server still has an active battle
        active_b_enter = self._get_server_active_battle(char_id)
        if active_b_enter is not None:
            self.logger.emit(
                "dungeon_enter_blocked_active_battle",
                level="INFO",
                char_id=char_id,
                dungeon=did,
                battle_id=active_b_enter.get("battleId") or active_b_enter.get("id"),
                phase=active_b_enter.get("phase"),
            )
            return {
                "action": "dungeon_enter",
                "dungeon": did,
                "status": "active_battle_pending",
                "server_active": True,
                "battle_fought": False,
            }
        req_keys = tuple(str(k) for k in (cfg.get("keys") or []) if str(k))
        if req_keys and dungeon_rules.count_items(char.get("inventory"), req_keys) <= 0:
            self.logger.emit(
                "dungeon_enter_missing_key", level="WARN", char_id=char_id, dungeon=did,
            )
            return {"action": "dungeon_enter", "dungeon": did, "status": "missing_key", "battle_fought": False}
        # Smart data-driven dungeon element selection (keeps Air when Fleet Arrow Rank >=4 beats Earth
        # via Vitralis egg-crack 0% Air res + 6 AP efficiency; respecs Earth only when net DPS wins)
        # AND preserves Vitality so respec never slashes Max HP!
        rec_elem = self._choose_dungeon_element(did, cfg, char, fallback_element=primary_elem)
        if rec_elem:
            try:
                cur_attrs = char.get("attributes") or attrs or {}
                unspent = int(char.get("characterPoints") or 0)
                min_vit = self._compute_dungeon_min_vitality_points(char)
                max_vit_ratio = float(getattr(self.config.economy, "dungeon_vitality_respec_max_ratio", 0.45))
                needs_reset, new_attrs = self.strategy.plan_attribute_allocation(
                    int(char.get("level") or 1),
                    cur_attrs,
                    unspent,
                    target_element=str(rec_elem),
                    min_vitality_points=min_vit,
                    max_vitality_ratio=max_vit_ratio,
                    preserve_vitality=True,
                )
                if new_attrs is not None:
                    if needs_reset:
                        self.scheduler.sleep_human()
                        self.client.reset_attributes(char_id)
                    self.scheduler.sleep_human()
                    char = self._hydrate_char(self.client.set_attributes(char_id, new_attrs))
                    self._persist_char_state(char)
                    self.logger.emit(
                        "dungeon_respec_applied", char_id=char_id, dungeon=did,
                        element=str(rec_elem), reset=needs_reset, attributes=new_attrs,
                    )
            except Exception as exc:
                self.logger.emit("dungeon_respec_failed", level="WARN", char_id=char_id,
                                 dungeon=did, element=str(rec_elem), error=str(exc)[:200])
        npc_pos = plan.entity_pos
        npc_id = plan.entity_id or cfg.get("npcId")
        mdef = self.catalog.maps.get(plan.target_map_id) or {}
        if npc_pos is None and npc_id:
            for npc in mdef.get("npcs") or []:
                if npc.get("id") == npc_id:
                    npc_pos = npc.get("position")
                    break
        if npc_pos:
            try:
                if npc_id:
                    ok_ent, _, char, err_ent = self._approach_entity_resilient(
                        char,
                        str(npc_id),
                        npc_pos,
                        adjacent=True,
                    )
                    if not ok_ent:
                        self.logger.emit("dungeon_gate_move_failed", level="WARN", char_id=char_id, error=str(err_ent)[:200])
                else:
                    self.client.move_to_position(
                        char_id, npc_pos, adjacent=True, current_pos=char.get("position"),
                        map_width=int(mdef.get("width", 24)), map_height=int(mdef.get("height", 24)),
                        blocked_positions=self._map_blocked_positions(str(plan.target_map_id)),
                        blocked_edges=self.catalog.map_blocked_edges(str(plan.target_map_id)),
                    )
            except Exception as exc:
                self.logger.emit("dungeon_gate_move_failed", level="WARN", char_id=char_id, error=str(exc)[:200])
        self.scheduler.sleep_human()
        try:
            self.client.enter_dungeon(char_id, did)
            refreshed = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(refreshed)
            new_map = str(refreshed.get("currentMapId") or "")
            if new_map not in (cfg.get("rooms") or []):
                cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
                cooldowns[did] = int(time.time()) + 300
                self.state.update(dungeon_cooldown_until=cooldowns)
                self.logger.emit(
                    "dungeon_enter_failed", level="WARN", char_id=char_id,
                    dungeon=did, error=f"character remained on map {new_map}",
                )
                return {"action": "dungeon_enter", "dungeon": did, "status": "enter_failed", "map_id": new_map, "battle_fought": False}
            self.logger.emit(
                "dungeon_entered", char_id=char_id, dungeon=did,
                map_id=new_map,
            )
            return {"action": "dungeon_enter", "dungeon": did, "map_id": new_map, "battle_fought": False}
        except Exception as exc:
            cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
            cooldowns[did] = int(time.time()) + 300
            self.state.update(dungeon_cooldown_until=cooldowns)
            self.logger.emit("dungeon_enter_failed", level="WARN", char_id=char_id,
                             dungeon=did, error=str(exc)[:240])
            return {"action": "dungeon_enter", "dungeon": did, "status": "enter_failed", "battle_fought": False}

    def _finalize_dungeon_battle_outcome(
        self,
        char_id: str,
        did: str,
        cfg: dict[str, Any],
        map_id: str,
        encounter_id: str,
        battle_res: dict[str, Any],
    ) -> dict[str, Any]:
        """Authoritatively classify a dungeon room battle result without premature fail/cooldown/leave."""
        eco = self.config.economy
        refreshed = self._hydrate_char(self.client.get_character(char_id))
        self._persist_char_state(refreshed)
        b_status = str(battle_res.get("status") or "").lower()
        winner = str(battle_res.get("winner") or "").lower()

        if not winner and b_status in (
            "too_far_skipped",
            "encounter_unavailable",
            "conflict_skipped",
            "encounter_required_skipped",
        ):
            self.logger.emit(
                "dungeon_room_skipped",
                level="WARN",
                char_id=char_id,
                dungeon=did,
                map_id=map_id,
                encounter_id=encounter_id,
                status=b_status,
            )
            return {
                "action": "dungeon_room",
                "status": b_status,
                "dungeon": did,
                "map_id": map_id,
                "battle_fought": False,
            }

        if winner == "player":
            rooms = list(cfg.get("rooms") or [])
            is_final_room = bool(rooms and map_id == rooms[-1])
            updates: dict[str, Any] = {
                "dungeon_rooms_cleared": int(self.state.data.get("dungeon_rooms_cleared", 0)) + 1,
            }
            if is_final_room:
                updates["dungeon_runs_completed"] = int(self.state.data.get("dungeon_runs_completed", 0)) + 1
                bumps = dict(self.state.data.get("dungeon_fail_level_bump") or {})
                if did in bumps:
                    bumps[did] = 0
                    updates["dungeon_fail_level_bump"] = bumps
            self.state.update(**updates)
            self._save_active_char_state()
            self.logger.emit(
                "dungeon_room_cleared",
                char_id=char_id,
                dungeon=did,
                map_id=map_id,
                encounter_id=encounter_id,
                next_map=refreshed.get("currentMapId"),
                run_completed=is_final_room,
            )
            return {
                "action": "dungeon_room",
                "status": "cleared",
                "dungeon": did,
                "map_id": map_id,
                "next_map": refreshed.get("currentMapId"),
                "battle_fought": True,
            }

        # V2.7: Never record dungeon_room_failed / 24h cooldown / leave_dungeon while server battle is still active!
        confirmed_ended = (
            bool(winner)
            or self._is_battle_completed(battle_res)
            or bool(battle_res.get("surrendered") and battle_res.get("server_completed"))
        )
        still_active = None
        if (
            battle_res.get("server_active")
            or b_status in ("active_battle_pending", "active_battle_backoff")
            or not confirmed_ended
        ):
            still_active = self._get_server_active_battle(char_id)

        if still_active is not None or b_status in ("active_battle_pending", "active_battle_backoff"):
            ret_status = "active_battle_backoff" if b_status == "active_battle_backoff" else "active_battle_pending"
            self.logger.emit(
                "dungeon_room_battle_still_active",
                level="INFO",
                char_id=char_id,
                dungeon=did,
                map_id=map_id,
                encounter_id=encounter_id,
                battle_id=(still_active or battle_res).get("battleId") or (still_active or battle_res).get("id"),
                phase=(still_active or battle_res).get("phase"),
                status=ret_status,
            )
            return {
                "action": "dungeon_room",
                "status": ret_status,
                "dungeon": did,
                "map_id": map_id,
                "server_active": True,
                "attempts": battle_res.get("attempts"),
                "battle_fought": False,
            }

        cooldowns = dict(self.state.data.get("dungeon_cooldown_until") or {})
        cooldowns[did] = int(time.time()) + int(eco.dungeon_fail_cooldown_hours) * 3600
        bumps = dict(self.state.data.get("dungeon_fail_level_bump") or {})
        bumps[did] = min(6, int(bumps.get(did) or 0) + 2)
        self.state.update(
            dungeon_cooldown_until=cooldowns,
            dungeon_fail_level_bump=bumps,
            dungeon_runs_failed=int(self.state.data.get("dungeon_runs_failed", 0)) + 1,
        )
        self._save_active_char_state()
        self.logger.emit(
            "dungeon_room_failed",
            level="WARN",
            char_id=char_id,
            dungeon=did,
            map_id=map_id,
            encounter_id=encounter_id,
            winner=winner,
            cooldown_hours=int(eco.dungeon_fail_cooldown_hours),
            level_bump=bumps[did],
        )
        # Leave safely ONLY when confirmed no active battle remains
        if str(refreshed.get("currentMapId") or "") in (cfg.get("rooms") or []):
            left_ok, _ = self._safe_leave_dungeon(char_id, did, map_id=map_id)
            if left_ok:
                refreshed = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(refreshed)
        return {
            "action": "dungeon_room",
            "status": "failed",
            "dungeon": did,
            "map_id": map_id,
            "winner": winner,
            "battle_fought": True,
        }

    def _execute_dungeon_room(
        self, char: dict[str, Any], plan: ActionPlan, primary_elem: str, attrs: dict[str, int]
    ) -> dict[str, Any]:
        eco = self.config.economy
        char_id = char["id"]
        map_id = str(char.get("currentMapId") or plan.target_map_id)
        did, cfg = self._find_dungeon_by_map(map_id)
        if not did or not cfg:
            return {"action": "dungeon_room", "status": "not_in_dungeon", "battle_fought": False}
        rooms = list(cfg.get("rooms") or [])
        is_final_room = bool(rooms and map_id == rooms[-1])
        heal_target_ratio = (
            float(getattr(eco, "dungeon_boss_heal_target_hp_ratio", 0.98))
            if is_final_room
            else float(eco.dungeon_heal_target_hp_ratio)
        )
        emergency_ratio = (
            float(getattr(eco, "dungeon_boss_emergency_leave_hp_ratio", 0.85))
            if is_final_room
            else float(eco.dungeon_emergency_leave_hp_ratio)
        )

        # V2.7: Check server active battle BEFORE any leave_dungeon / heal / start_battle!
        mdef = self.catalog.maps.get(map_id) or {}
        entities = mdef.get("entities") or mdef.get("encounters") or []
        enc = next((e for e in entities if e.get("kind") == "encounter" and e.get("id")), None)
        types = list(enc.get("dungeonEncounterTypes") or []) if enc else []
        enc_id_str = str(enc["id"]) if enc else f"{did}-{map_id.lower()}"
        fight_elem = self._choose_dungeon_element(did, cfg, char, fallback_element=primary_elem)

        active_server_battle = self._get_server_active_battle(char_id)
        if active_server_battle is not None:
            self.logger.emit(
                "dungeon_room_reconciling_active_battle",
                level="INFO",
                char_id=char_id,
                dungeon=did,
                map_id=map_id,
                battle_id=active_server_battle.get("battleId") or active_server_battle.get("id"),
                phase=active_server_battle.get("phase"),
            )
            reconciled = self._reconcile_active_battle(
                char_id,
                fight_elem,
                attrs,
                active_battle=active_server_battle,
                in_dungeon=True,
                cur_map=map_id,
                priority_monsters=dungeon_rules.target_priority_order(types) if types else self._dungeon_room_priority_types(map_id),
            )
            if reconciled.get("status") == "cleared_on_server":
                refreshed = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(refreshed)
                return {
                    "action": "dungeon_room",
                    "status": "cleared_on_server",
                    "dungeon": did,
                    "map_id": map_id,
                    "battle_fought": False,
                }
            return self._finalize_dungeon_battle_outcome(
                char_id, did, cfg, map_id, enc_id_str, reconciled
            )

        def _hp_meals(c: dict[str, Any]) -> int:
            return dungeon_rules.count_items(c.get("inventory"), dungeon_rules.HP_MEAL_IDS)

        def _safe_leave(reason_tag: str, cur_hp: int, cur_max_hp: int, cur_meals: int, cur_energy: int) -> dict[str, Any]:
            left_ok, leave_st = self._safe_leave_dungeon(char_id, did, map_id=map_id)
            if not left_ok and leave_st == "active_battle":
                return {
                    "action": "dungeon_room",
                    "status": "active_battle_pending",
                    "dungeon": did,
                    "map_id": map_id,
                    "server_active": True,
                    "battle_fought": False,
                }
            refreshed = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(refreshed)
            self.logger.emit(
                "dungeon_emergency_left", char_id=char_id, dungeon=did, map_id=map_id,
                reason=reason_tag, hp=cur_hp, max_hp=cur_max_hp, hp_meals=cur_meals, energy=cur_energy,
            )
            return {"action": "dungeon_room", "status": "emergency_left", "dungeon": did, "reason": reason_tag, "battle_fought": False}

        max_hp = self._char_max_hp(char)
        hp = int(char.get("hp") or 0)
        energy = int(char.get("energy") if char.get("energy") is not None else 1000)
        if energy < int(self.config.combat.min_energy_to_fight):
            return _safe_leave("low_energy", hp, max_hp, _hp_meals(char), energy)
        if dungeon_rules.should_emergency_leave(hp, max_hp, _hp_meals(char), threshold=emergency_ratio):
            return _safe_leave("low_hp_no_meals", hp, max_hp, _hp_meals(char), energy)

        # Between-room healing with HP meals up to target ratio (higher 98% target before final boss room)
        if max_hp > 0 and (hp / max_hp) < heal_target_ratio:
            char, used = self._eat_hp_meals_until(char_id, char, heal_target_ratio)
            max_hp = self._char_max_hp(char)
            hp = int(char.get("hp") or 0)
            if used:
                self.logger.emit("dungeon_between_room_healed", char_id=char_id, dungeon=did,
                                 map_id=map_id, meals_used=used, hp=hp, max_hp=max_hp)
            if dungeon_rules.should_emergency_leave(hp, max_hp, _hp_meals(char), threshold=emergency_ratio):
                return _safe_leave("low_hp_after_heal", hp, max_hp, _hp_meals(char), energy)

        if not enc:
            self.logger.emit("dungeon_encounter_missing", level="WARN", char_id=char_id, map_id=map_id)
            return {"action": "dungeon_room", "status": "no_encounter", "dungeon": did, "battle_fought": False}
        group = {
            "id": enc["id"],
            "mapId": map_id,
            "position": enc.get("position") or {"x": 12, "y": 9},
            "encounterType": types[0] if types else None,
            "enemyEncounterTypes": types,
            "size": len(types),
        }
        self._battle_priority_monsters = dungeon_rules.target_priority_order(types)
        try:
            battle_res = self._engage_encounter_group(char, group, fight_elem, attrs, is_dungeon=True)
        finally:
            self._battle_priority_monsters = []
        return self._finalize_dungeon_battle_outcome(
            char_id, did, cfg, map_id, enc_id_str, battle_res
        )

    def _execute_action_plan(
        self,
        char: dict[str, Any],
        plan: ActionPlan,
        primary_elem: str,
        attrs: dict[str, int],
        *,
        world: Optional[dict[str, Any]] = None,
    ) -> dict[str, Any]:
        """Execute a planned travel + quest/interact/combat step and return structured outcome."""
        char_id = char["id"]
        cur_map = str(char.get("currentMapId", "LW-H0"))

        if plan.kind == "dungeon_heal_fountain":
            healed = self._heal_at_fountain(char)
            h_max = max(1, self._char_max_hp(healed))
            h_hp = int(healed.get("hp") or 0)
            if h_hp < dungeon_rules.dungeon_min_hp(h_max):
                self._dungeon_fountain_heal_cooldown_until = int(time.time()) + 60
                self.logger.emit(
                    "dungeon_fountain_topup_incomplete",
                    level="WARN",
                    char_id=char_id,
                    hp=h_hp,
                    max_hp=h_max,
                    min_hp=dungeon_rules.dungeon_min_hp(h_max),
                )
            else:
                self._dungeon_fountain_heal_cooldown_until = 0
            return {
                "action": "dungeon_heal_fountain",
                "status": "healed",
                "hp": h_hp,
                "max_hp": h_max,
                "battle_fought": False,
            }

        # 1. Travel to target map if needed (component-aware when entity_pos is known)
        if cur_map != plan.target_map_id:
            try:
                self.client.travel_to_map(
                    char_id,
                    cur_map,
                    plan.target_map_id,
                    self.catalog,
                    current_pos=char.get("position"),
                    goal_pos=plan.entity_pos,
                    goal_adjacent=plan.adjacent,
                    on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
                )
                char = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(char)
                world = None  # Refresh world on new map when needed
            except (ColyseusCommandError, RuntimeError) as exc:
                if DawnGlassClient.is_no_path_error(exc) or "no reachable route" in str(exc).lower():
                    self.logger.emit(
                        "plan_travel_unreachable",
                        level="WARN",
                        char_id=char_id,
                        plan_kind=plan.kind,
                        quest_id=plan.quest_id,
                        from_map=cur_map,
                        target_map=plan.target_map_id,
                        entity_id=plan.entity_id,
                        error=str(exc)[:240],
                    )
                    return {
                        "action": plan.kind,
                        "quest_id": plan.quest_id,
                        "entity_id": plan.entity_id,
                        "status": "entity_unreachable",
                        "error": str(exc)[:240],
                        "battle_fought": False,
                    }
                raise

        cur_map_now = str(char.get("currentMapId", ""))
        mdef = self.catalog.maps.get(cur_map_now) or {}
        mw, mh = int(mdef.get("width", 24)), int(mdef.get("height", 24))

        # 2. Execute step on target map
        if plan.kind == "dungeon_room":
            return self._execute_dungeon_room(char, plan, primary_elem, attrs)
        if plan.kind == "dungeon_withdraw_key":
            did_w = str(plan.dungeon_id or "rootglass")
            cfg_w = (self._dungeon_defs() or {}).get(did_w) or {}
            keys_w = tuple(str(k) for k in (cfg_w.get("keys") or []) if str(k))
            char, ok_w, st_w = self._withdraw_dungeon_key_from_bank(
                char, char_id, did_w, keys_w, already_at_bank=False
            )
            return {
                "action": "dungeon_withdraw_key",
                "dungeon": did_w,
                "status": st_w,
                "has_key": ok_w,
                "battle_fought": False,
            }
        if plan.kind == "dungeon_recover_key" and plan.quest_id:
            if plan.entity_id and plan.entity_pos:
                ok_ent, _, char, err_ent = self._approach_entity_resilient(
                    char,
                    plan.entity_id,
                    plan.entity_pos,
                    adjacent=True,
                    world=world,
                )
                if not ok_ent:
                    return {
                        "action": "dungeon_recover_key",
                        "quest_id": plan.quest_id,
                        "entity_id": plan.entity_id,
                        "status": "entity_unreachable",
                        "error": err_ent,
                        "battle_fought": False,
                    }
            did_rec, cfg_rec = self._find_dungeon_by_entrance(cur_map_now)
            did_eff = str(did_rec or plan.dungeon_id or "rootglass")
            if not cfg_rec:
                cfg_rec = (self._dungeon_defs() or {}).get(did_eff) or {}
            keys_rec = tuple(str(k) for k in (cfg_rec.get("keys") or []) if str(k))
            self.scheduler.sleep_human(multiplier=0.5)
            try:
                refreshed = self._hydrate_char(
                    self.client.quest_action(char_id, "recover_key", plan.quest_id)
                )
                self._persist_char_state(refreshed)
                self.state.update(dungeon_key_recover_cooldown_until=0)
                self.logger.emit(
                    "dungeon_initiate_key_recovered",
                    char_id=char_id,
                    dungeon=did_eff,
                    quest_id=plan.quest_id,
                )
                return {
                    "action": "dungeon_recover_key",
                    "quest_id": plan.quest_id,
                    "status": "recovered",
                    "battle_fought": False,
                }
            except Exception as exc:
                if self._is_quest_key_owned_error(exc):
                    char, has_inv_now, owned_status = self._handle_quest_key_owned(
                        char, char_id, did_eff, keys_rec, exc
                    )
                    return {
                        "action": "dungeon_recover_key",
                        "quest_id": plan.quest_id,
                        "dungeon": did_eff,
                        "status": owned_status,
                        "has_key": has_inv_now,
                        "battle_fought": False,
                    }
                self.state.update(dungeon_key_recover_cooldown_until=int(time.time()) + 1800)
                self.logger.emit(
                    "dungeon_key_recover_failed",
                    level="WARN",
                    char_id=char_id,
                    dungeon=did_eff,
                    error=str(exc)[:200],
                )
                return {
                    "action": "dungeon_recover_key",
                    "quest_id": plan.quest_id,
                    "status": "failed",
                    "error": str(exc)[:200],
                    "battle_fought": False,
                }
        if plan.kind == "dungeon_enter":
            if not self.scheduler.is_within_active_hours():
                reason = self.scheduler.outside_active_hours_reason()
                self.logger.emit("scheduler_paused", reason=reason, blocked_action="dungeon_enter")
                return {
                    "action": "dungeon_enter",
                    "status": "paused_outside_active_hours",
                    "reason": reason,
                    "battle_fought": False,
                }
            return self._execute_dungeon_enter(char, plan, primary_elem, attrs)

        if plan.kind == "claim_quest" and plan.quest_id:
            if plan.entity_id and plan.entity_pos:
                ok_ent, _, char, err_ent = self._approach_entity_resilient(
                    char,
                    plan.entity_id,
                    plan.entity_pos,
                    adjacent=True,
                    world=world,
                )
                if not ok_ent:
                    return {
                        "action": "claim_quest",
                        "quest_id": plan.quest_id,
                        "entity_id": plan.entity_id,
                        "status": "entity_unreachable",
                        "error": err_ent,
                        "battle_fought": False,
                    }
            self.scheduler.sleep_human(multiplier=0.5)
            try:
                updated = self._hydrate_char(self.client.quest_action(char_id, "claim", plan.quest_id))
                self.state.update(quests_completed=int(self.state.data.get("quests_completed", 0)) + 1)
                self._clear_quest_blocked(plan.quest_id)
                self._persist_char_state(updated)
                self.logger.emit("quest_claimed", char_id=char_id, quest_id=plan.quest_id, gold=updated.get("gold"), xp=updated.get("xp"))
            except ApiHttpError as exc:
                if exc.status == 409:
                    self.logger.emit("quest_claim_conflict", level="WARN", char_id=char_id, quest_id=plan.quest_id, error=str(exc))
                    return {"action": "claim_quest", "quest_id": plan.quest_id, "status": "conflict_skipped", "battle_fought": False}
                raise
            return {"action": "claim_quest", "quest_id": plan.quest_id, "battle_fought": False}

        if plan.kind == "accept_quest" and plan.quest_id:
            if plan.entity_id and plan.entity_pos:
                ok_ent, _, char, err_ent = self._approach_entity_resilient(
                    char,
                    plan.entity_id,
                    plan.entity_pos,
                    adjacent=True,
                    world=world,
                )
                if not ok_ent:
                    return {
                        "action": "accept_quest",
                        "quest_id": plan.quest_id,
                        "entity_id": plan.entity_id,
                        "status": "entity_unreachable",
                        "error": err_ent,
                        "battle_fought": False,
                    }
            self.scheduler.sleep_human(multiplier=0.5)
            try:
                updated = self._hydrate_char(self.client.quest_action(char_id, "accept", plan.quest_id))
                self._clear_quest_blocked(plan.quest_id)
                self._persist_char_state(updated)
                self.logger.emit("quest_accepted", char_id=char_id, quest_id=plan.quest_id)
            except ApiHttpError as exc:
                if exc.status == 409:
                    self.logger.emit("quest_accept_conflict", level="WARN", char_id=char_id, quest_id=plan.quest_id, error=str(exc))
                    return {"action": "accept_quest", "quest_id": plan.quest_id, "status": "conflict_skipped", "battle_fought": False}
                raise
            try:
                self.scheduler.sleep_human(multiplier=0.35)
                tracked = self._hydrate_char(self.client.quest_action(char_id, "track", plan.quest_id))
                self._persist_char_state(tracked)
            except Exception as exc:
                self.logger.emit("quest_track_failed", level="WARN", quest_id=plan.quest_id, error=str(exc))
            return {"action": "accept_quest", "quest_id": plan.quest_id, "battle_fought": False}

        if plan.kind == "quest_visit":
            # If we were already standing on target_map_id before the visit objective activated,
            # step out to an adjacent map and re-enter so the server visit trigger fires cleanly.
            if cur_map == plan.target_map_id:
                exits = (self.catalog.maps.get(cur_map) or {}).get("exits") or []
                neighbor = next((e.get("destinationMapId") for e in exits if e.get("destinationMapId") in self.catalog.maps), None)
                if neighbor:
                    self.client.travel_to_map(
                        char_id, cur_map, neighbor, self.catalog, current_pos=char.get("position")
                    )
                    char = self._hydrate_char(self.client.get_character(char_id))
                    self.scheduler.sleep_human(multiplier=0.4)
                    self.client.travel_to_map(
                        char_id, neighbor, plan.target_map_id, self.catalog, current_pos=char.get("position")
                    )
                    char = self._hydrate_char(self.client.get_character(char_id))
                    self._persist_char_state(char)
            self.logger.emit("quest_visited_map", char_id=char_id, quest_id=plan.quest_id, map_id=plan.target_map_id)
            return {"action": "quest_visit", "quest_id": plan.quest_id, "map_id": plan.target_map_id, "battle_fought": False}

        if plan.kind in ("quest_lantern", "quest_talk", "quest_inspect") and plan.entity_id:
            ent_pos = self._resolve_live_entity_pos(plan.entity_id, plan.entity_pos, world)
            if ent_pos is None:
                # Resolve dynamic entity coordinates (e.g. vestige `trace_<npc>`) from live world snapshot
                world_now = self.client.get_world(char_id)
                world = world_now
                ent_pos = self._resolve_live_entity_pos(plan.entity_id, None, world_now)
            if ent_pos is None:
                self.logger.emit("quest_entity_not_found", level="WARN", char_id=char_id, kind=plan.kind, entity_id=plan.entity_id, map_id=char.get("currentMapId"))
                return {"action": plan.kind, "quest_id": plan.quest_id, "status": "entity_not_found", "battle_fought": False}
            ok_ent, snap, char, err_ent = self._approach_entity_resilient(
                char,
                plan.entity_id,
                ent_pos,
                adjacent=plan.adjacent,
                world=world,
            )
            if not ok_ent:
                return {
                    "action": plan.kind,
                    "quest_id": plan.quest_id,
                    "entity_id": plan.entity_id,
                    "status": "entity_unreachable",
                    "error": err_ent,
                    "battle_fought": False,
                }
            if isinstance(snap, dict) and snap.get("character"):
                self._persist_char_state(self._hydrate_char(snap["character"]))
            self.logger.emit("quest_entity_interacted", char_id=char_id, kind=plan.kind, quest_id=plan.quest_id, entity_id=plan.entity_id)
            return {"action": plan.kind, "quest_id": plan.quest_id, "entity_id": plan.entity_id, "battle_fought": False}

        if plan.kind == "quest_harvest":
            # Enforce profession level, stack cap < 990, and bag slot guardrails before harvesting
            if plan.resource_id:
                spec = self.catalog.resource_spec(plan.resource_id)
                if spec:
                    req_lv = int(spec.get("requiredLevel") or 1)
                    if self.catalog.profession_level(char, str(spec.get("professionId") or "")) < req_lv:
                        self.logger.emit(
                            "quest_resource_prof_level_low", level="WARN", char_id=char_id,
                            resource_id=plan.resource_id, required_level=req_lv,
                        )
                        return {"action": "quest_harvest", "quest_id": plan.quest_id, "status": "profession_level_required", "battle_fought": False}
                used, cap = self._bag_used_and_cap(char)
                have_stack = sum(
                    int(i.get("quantity") if i.get("quantity") is not None else 1)
                    for i in (char.get("inventory") or [])
                    if not i.get("equipped") and str(i.get("definitionId") or i.get("itemId") or "") == str(plan.resource_id)
                )
                if have_stack >= 990 or (have_stack <= 0 and used >= cap):
                    self.logger.emit(
                        "quest_resource_bag_guard", level="WARN", char_id=char_id,
                        resource_id=plan.resource_id, have_stack=have_stack, bag_used=used, bag_cap=cap,
                    )
                    return {"action": "quest_harvest", "quest_id": plan.quest_id, "status": "bag_full_or_stack_cap", "battle_fought": False}

            ent_id = plan.entity_id
            ent_pos = plan.entity_pos
            live_world = world if (isinstance(world, dict) and cur_map == plan.target_map_id) else None
            if plan.resource_id:
                if live_world is None:
                    try:
                        live_world = self.client.get_world(char_id)
                    except Exception:
                        live_world = None
                if isinstance(live_world, dict) and isinstance(live_world.get("adventureEntities"), list) and live_world["adventureEntities"]:
                    picked = self._pick_live_resource_node(char, live_world, plan.resource_id, preferred_entity_id=ent_id)
                    if picked is not None:
                        ent_id, ent_pos = picked
                    else:
                        ent_id, ent_pos = None, None
            if not ent_id or not ent_pos:
                self.logger.emit("quest_resource_unavailable", level="INFO", char_id=char_id, resource_id=plan.resource_id, map_id=char.get("currentMapId"))
                return {"action": "quest_harvest", "quest_id": plan.quest_id, "status": "resource_unavailable", "battle_fought": False}
            adv_entities = list(live_world.get("adventureEntities") or []) if isinstance(live_world, dict) else None
            blocked_positions = self._map_blocked_positions(cur_map_now, adv_entities)
            try:
                self.client.approach_and_interact(
                    char_id, ent_id, ent_pos, adjacent=True,
                    current_pos=char.get("position"), map_width=mw, map_height=mh,
                    blocked_positions=blocked_positions,
                    blocked_edges=self.catalog.map_blocked_edges(cur_map_now),
                )
                self._set_node_cooldown(ent_id, plan.resource_id)
                time.sleep(5.15 + random.uniform(0.0, 1.15))  # ~5s gather channel + human jitter
                refreshed = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(refreshed)
                self.state.update(
                    gather_nodes_harvested=int(self.state.data.get("gather_nodes_harvested", 0)) + 1
                )
                self.logger.emit("quest_resource_harvested", char_id=char_id, quest_id=plan.quest_id, resource_id=plan.resource_id, entity_id=ent_id)
                self._claim_ready_achievements(char_id, refreshed)
                return {"action": "quest_harvest", "quest_id": plan.quest_id, "resource_id": plan.resource_id, "entity_id": ent_id, "battle_fought": False}
            except (ColyseusCommandError, ApiHttpError) as exc:
                self._set_node_cooldown(ent_id, plan.resource_id)
                self.logger.emit(
                    "quest_resource_gather_failed", level="WARN", char_id=char_id,
                    quest_id=plan.quest_id, resource_id=plan.resource_id, entity_id=ent_id,
                    error=str(exc)[:240],
                )
                return {"action": "quest_harvest", "quest_id": plan.quest_id, "resource_id": plan.resource_id, "status": "node_unavailable", "battle_fought": False}

        if plan.kind == "quest_craft" and plan.recipe_id:
            recipe = self.catalog.recipes.get(plan.recipe_id) or {}
            prof = str(recipe.get("professionId") or "")
            outdoor_ws = self.catalog.workshop_for_profession(prof)
            indoor_ws = self.catalog.find_workshop(prof, prefer_outdoor=False) if prof else None
            ws_candidates: list[tuple[str, dict[str, Any]]] = []
            for cand in (outdoor_ws, indoor_ws):
                if cand and cand[0] and cand[1] and all(cand[0] != x[0] for x in ws_candidates):
                    ws_candidates.append(cand)
            if not ws_candidates:
                ws_id = str(plan.workshop_id or f"{prof}-workshop")
                ws_candidates = [(str(char.get("currentMapId") or ""), {"id": ws_id, "approach": None})]

            last_err_code: Optional[str] = None
            for ws_map, ws_def in ws_candidates:
                ws_id = str(plan.workshop_id or ws_def.get("id") or f"{prof}-workshop")
                if ws_map and str(char.get("currentMapId") or "") != str(ws_map):
                    try:
                        self.client.travel_to_map(
                            char_id, str(char.get("currentMapId") or ""), str(ws_map),
                            self.catalog, current_pos=char.get("position"),
                            on_hop=lambda snap: self._persist_char_state(self._hydrate_char(snap["character"])),
                        )
                        char = self._hydrate_char(self.client.get_character(char_id))
                        self._persist_char_state(char)
                    except Exception as exc:
                        self.logger.emit("quest_craft_travel_failed", level="WARN", char_id=char_id, workshop_id=ws_id, map_id=ws_map, error=str(exc)[:200])
                        continue
                approach = ws_def.get("approach")
                if isinstance(approach, dict) and "x" in approach and "y" in approach:
                    mdef_ws = self.catalog.maps.get(str(ws_map)) or {}
                    try:
                        self.client.move_to_position(
                            char_id, approach,
                            current_pos=char.get("position"),
                            map_width=int(mdef_ws.get("width", 24)),
                            map_height=int(mdef_ws.get("height", 24)),
                            blocked_positions=self._map_blocked_positions(str(ws_map)),
                            blocked_edges=self.catalog.map_blocked_edges(str(ws_map)),
                        )
                    except Exception as exc:
                        self.logger.emit("quest_craft_move_failed", level="WARN", char_id=char_id, workshop_id=ws_id, error=str(exc)[:200])
                        return {"action": "quest_craft", "quest_id": plan.quest_id, "recipe_id": plan.recipe_id, "status": "workshop_unreachable", "battle_fought": False}
                self.scheduler.sleep_human()
                try:
                    res = self.client.craft_recipe(
                        char_id, str(plan.recipe_id), ws_id, quantity=int(plan.craft_quantity or 1)
                    )
                    refreshed = self._hydrate_char(self.client.get_character(char_id))
                    self._persist_char_state(refreshed)
                    self.state.update(crafts_completed=int(self.state.data.get("crafts_completed", 0)) + 1)
                    self.logger.emit(
                        "quest_crafted", char_id=char_id, quest_id=plan.quest_id,
                        recipe_id=plan.recipe_id, workshop_id=ws_id, map_id=ws_map,
                        result=str(res.get("result", ""))[:120] if isinstance(res, dict) else "",
                    )
                    self._claim_ready_achievements(char_id, refreshed)
                    return {"action": "quest_craft", "quest_id": plan.quest_id, "recipe_id": plan.recipe_id, "workshop_id": ws_id, "battle_fought": False}
                except ApiHttpError as exc:
                    last_err_code = exc.code
                    code_up = (exc.code or "").upper()
                    body_up = (exc.body or "").upper()
                    if exc.status == 422 and (code_up == "WORKSHOP_REQUIRED" or "WORKSHOP_REQUIRED" in body_up):
                        self.logger.emit(
                            "quest_craft_workshop_fallback", level="WARN", char_id=char_id,
                            recipe_id=plan.recipe_id, workshop_id=ws_id, map_id=ws_map,
                        )
                        continue
                    self.logger.emit(
                        "quest_craft_failed", level="WARN", char_id=char_id, recipe_id=plan.recipe_id,
                        status=exc.status, error_code=exc.code, error=str(exc)[:240],
                    )
                    return {"action": "quest_craft", "quest_id": plan.quest_id, "recipe_id": plan.recipe_id,
                            "status": "craft_failed", "error_code": exc.code, "battle_fought": False}
                except Exception as exc:
                    self.logger.emit(
                        "quest_craft_failed", level="WARN", char_id=char_id, recipe_id=plan.recipe_id,
                        error=str(exc)[:240],
                    )
                    return {"action": "quest_craft", "quest_id": plan.quest_id, "recipe_id": plan.recipe_id,
                            "status": "craft_failed", "battle_fought": False}
            return {"action": "quest_craft", "quest_id": plan.quest_id, "recipe_id": plan.recipe_id,
                    "status": "craft_failed", "error_code": last_err_code, "battle_fought": False}

        if plan.kind == "gather":
            ent_id = plan.entity_id
            ent_pos = plan.entity_pos
            res_id = plan.resource_id
            live_world = world if (isinstance(world, dict) and cur_map == plan.target_map_id) else None
            # V3.1: After cross-map travel (world is None) or when entity_id is missing, resolve a live available node
            if live_world is None or not ent_id or not ent_pos:
                if live_world is None:
                    try:
                        live_world = self.client.get_world(char_id)
                    except Exception:
                        live_world = None
                if isinstance(live_world, dict) and isinstance(live_world.get("adventureEntities"), list) and live_world["adventureEntities"]:
                    picked = (
                        self._pick_live_resource_node(char, live_world, res_id, preferred_entity_id=ent_id)
                        if res_id
                        else None
                    )
                    if picked is not None:
                        ent_id, ent_pos = picked
                    else:
                        alt_fb = self.strategy._plan_fallback_gather(
                            char,
                            live_world,
                            cur_map_now,
                            excluded_entity_ids=self._active_node_cooldown_ids(char_id, cur_map_now),
                            allow_cross_map=False,
                        )
                        if alt_fb is not None and alt_fb.entity_id and alt_fb.entity_pos:
                            ent_id = alt_fb.entity_id
                            ent_pos = alt_fb.entity_pos
                            res_id = alt_fb.resource_id
                        else:
                            ent_id, ent_pos = None, None
            if not ent_id or not ent_pos:
                self._mark_gather_map_blocked(cur_map_now)
                self.logger.emit(
                    "gather_map_depleted",
                    level="INFO",
                    char_id=char_id,
                    map_id=cur_map_now,
                    resource_id=res_id,
                )
                return {
                    "action": "gather",
                    "resource_id": res_id,
                    "status": "node_unavailable",
                    "map_depleted": True,
                    "battle_fought": False,
                }
            adv_entities = list(live_world.get("adventureEntities") or []) if isinstance(live_world, dict) else None
            blocked_positions = self._map_blocked_positions(cur_map_now, adv_entities)
            try:
                self.client.approach_and_interact(
                    char_id, ent_id, ent_pos, adjacent=True,
                    current_pos=char.get("position"), map_width=mw, map_height=mh,
                    blocked_positions=blocked_positions,
                    blocked_edges=self.catalog.map_blocked_edges(cur_map_now),
                )
                self._set_node_cooldown(ent_id, res_id)
                self.state.update(last_opportunistic_gather_at=int(time.time()))
                time.sleep(5.15 + random.uniform(0.0, 1.15))
                refreshed = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(refreshed)
                self.state.update(
                    gather_nodes_harvested=int(self.state.data.get("gather_nodes_harvested", 0)) + 1
                )
                self.logger.emit(
                    "resource_gathered", char_id=char_id, resource_id=res_id,
                    entity_id=ent_id, map_id=str(char.get("currentMapId") or ""),
                )
                self._claim_ready_achievements(char_id, refreshed)
                return {"action": "gather", "resource_id": res_id, "entity_id": ent_id, "battle_fought": False}
            except (ColyseusCommandError, ApiHttpError) as exc:
                self._set_node_cooldown(ent_id, res_id)
                self.logger.emit(
                    "resource_gather_failed", level="WARN", char_id=char_id,
                    resource_id=res_id, entity_id=ent_id, error=str(exc)[:240],
                )
                return {"action": "gather", "resource_id": res_id, "entity_id": ent_id, "status": "node_unavailable", "battle_fought": False}

        if plan.kind in ("quest_kill", "hunt"):
            if not self.scheduler.is_within_active_hours():
                reason = self.scheduler.outside_active_hours_reason()
                self.logger.emit("scheduler_paused", reason=reason, blocked_action=plan.kind)
                return {
                    "action": plan.kind,
                    "quest_id": plan.quest_id,
                    "status": "paused_outside_active_hours",
                    "reason": reason,
                    "battle_fought": False,
                }
            exclude_ids = self._active_too_far_skips()
            blacklisted_keys = self._active_lost_encounter_keys()
            consec_losses = int(self.state.data.get("consecutive_losses", 0))
            skipped_blacklisted: list[dict[str, Any]] = []
            adventure_entities = (
                list(world.get("adventureEntities") or [])
                if isinstance(world, dict) and cur_map == plan.target_map_id
                else None
            )
            char = self._apply_live_encounters_to_char(char)

            def _pick_group_for_plan(ch: dict[str, Any]) -> Optional[dict[str, Any]]:
                if plan.kind == "quest_kill" and plan.monster_id:
                    grp = self.strategy.choose_safe_encounter_group(
                        ch,
                        target_monster_id=plan.monster_id,
                        exclude_ids=exclude_ids,
                        blacklisted_keys=blacklisted_keys,
                        consecutive_losses=consec_losses,
                        skipped_blacklisted_out=skipped_blacklisted,
                        require_target_match=True,
                        primary_element=primary_elem,
                    )
                    if grp is not None:
                        return grp
                    # Only fall back to another safe mob on the same map if target was solely excluded by temporary too_far
                    ev_map = self.strategy.evaluate_map_encounters(
                        ch,
                        str(ch.get("currentMapId") or ""),
                        target_monster_id=plan.monster_id,
                        exclude_ids=exclude_ids,
                        blacklisted_keys=blacklisted_keys,
                        consecutive_losses=consec_losses,
                        primary_element=primary_elem,
                    )
                    if ev_map["excluded_matching"] and ev_map["safe_any"] and not ev_map["blacklisted_matching"]:
                        return self.strategy.choose_safe_encounter_group(
                            ch,
                            target_monster_id=plan.monster_id,
                            exclude_ids=exclude_ids,
                            blacklisted_keys=blacklisted_keys,
                            consecutive_losses=consec_losses,
                            require_target_match=False,
                            primary_element=primary_elem,
                        )
                    return None
                return self.strategy.choose_safe_encounter_group(
                    ch,
                    target_monster_id=plan.monster_id,
                    exclude_ids=exclude_ids,
                    blacklisted_keys=blacklisted_keys,
                    consecutive_losses=consec_losses,
                    skipped_blacklisted_out=skipped_blacklisted,
                    primary_element=primary_elem,
                )

            group = _pick_group_for_plan(char)
            if group is None:
                # Refresh world once in case groups just respawned (never sleep past rest boundary)
                respawn_wait = self.scheduler.clamp_delay_to_active_window(2.0 + random.uniform(0.0, 1.5))
                if respawn_wait > 0.0:
                    time.sleep(respawn_wait)
                if not self.scheduler.is_within_active_hours():
                    reason = self.scheduler.outside_active_hours_reason()
                    self.logger.emit("scheduler_paused", reason=reason, blocked_action=plan.kind)
                    return {
                        "action": plan.kind,
                        "quest_id": plan.quest_id,
                        "status": "paused_outside_active_hours",
                        "reason": reason,
                        "battle_fought": False,
                    }
                refreshed_world = self.client.get_world(char_id)
                if isinstance(refreshed_world, dict):
                    if refreshed_world.get("character"):
                        char = self._hydrate_char(refreshed_world["character"])
                        char = self._apply_live_encounters_to_char(char)
                    if isinstance(refreshed_world.get("adventureEntities"), list):
                        adventure_entities = list(refreshed_world["adventureEntities"])
                group = _pick_group_for_plan(char)

            if skipped_blacklisted:
                seen_bl_ids: set[str] = set()
                for bg in skipped_blacklisted:
                    bg_id = str(bg.get("id") or "")
                    if bg_id in seen_bl_ids:
                        continue
                    seen_bl_ids.add(bg_id)
                    bg_enemies = list(bg.get("enemyEncounterTypes") or ([bg.get("encounterType")] if bg.get("encounterType") else []))
                    self.logger.emit(
                        "encounter_skipped_blacklisted",
                        level="INFO",
                        char_id=char_id,
                        map_id=char.get("currentMapId"),
                        encounter_id=bg_id or None,
                        signature=encounter_group_signature(bg, map_id=str(char.get("currentMapId") or "")),
                        group_size=len(bg_enemies) or int(bg.get("size") or 0),
                        target_monster=plan.monster_id,
                    )

            if group is not None:
                if not self.scheduler.is_within_active_hours():
                    reason = self.scheduler.outside_active_hours_reason()
                    self.logger.emit("scheduler_paused", reason=reason, blocked_action=plan.kind)
                    return {
                        "action": plan.kind,
                        "quest_id": plan.quest_id,
                        "status": "paused_outside_active_hours",
                        "reason": reason,
                        "battle_fought": False,
                    }
                # V3.2 HP readiness guard: require >= high_threat_min_hp_ratio (92%) before engaging size-4 or >2.25x eff-HP packs
                cur_lv_now = int(char.get("level", 1))
                cur_max_hp_now = self._char_max_hp(char)
                cur_hp_now = int(char.get("hp", cur_max_hp_now))
                hi_hp_ratio = float(getattr(self.config.combat, "high_threat_min_hp_ratio", 0.92))
                if (
                    cur_max_hp_now > 0
                    and self.strategy.is_high_threat_encounter(
                        group, cur_lv_now, primary_element=primary_elem, player_max_hp=cur_max_hp_now
                    )
                    and cur_hp_now < int(cur_max_hp_now * hi_hp_ratio)
                ):
                    self.logger.emit(
                        "high_threat_hp_guard_heal",
                        level="INFO",
                        char_id=char_id,
                        encounter_id=group.get("id"),
                        hp=cur_hp_now,
                        max_hp=cur_max_hp_now,
                        required_hp=int(cur_max_hp_now * hi_hp_ratio),
                    )
                    char = self._heal_at_fountain(char)
                    return {
                        "action": plan.kind,
                        "quest_id": plan.quest_id,
                        "encounter_id": group.get("id"),
                        "status": "healed_before_high_threat",
                        "battle_fought": False,
                    }
                battle_res = self._engage_encounter_group(
                    char,
                    group,
                    primary_elem,
                    attrs,
                    adventure_entities=adventure_entities,
                )
                refreshed = self._hydrate_char(self.client.get_character(char_id))
                self._persist_char_state(refreshed)
                out = {
                    "action": plan.kind,
                    "quest_id": plan.quest_id,
                    "encounter_id": group["id"],
                    "monster_id": group.get("encounterType"),
                    "battle_fought": battle_res.get("phase") == "COMPLETED",
                    "battle_winner": battle_res.get("winner"),
                }
                if battle_res.get("status"):
                    out["status"] = battle_res["status"]
                if battle_res.get("too_far_attempts"):
                    out["too_far_attempts"] = battle_res["too_far_attempts"]
                if battle_res.get("encounter_required_attempts"):
                    out["encounter_required_attempts"] = battle_res["encounter_required_attempts"]
                return out

            block_reason = "blacklisted" if skipped_blacklisted else "no_safe_encounter_available"
            self.logger.emit(
                "no_safe_encounter_available",
                level="INFO",
                char_id=char_id,
                map_id=char.get("currentMapId"),
                target_monster=plan.monster_id,
            )
            return {
                "action": plan.kind,
                "status": "waiting_respawn",
                "block_reason": block_reason,
                "battle_fought": False,
            }

        return {"action": plan.kind, "battle_fought": False}

    def run_single_cycle(self, *, allow_idle_skip: bool = True) -> dict[str, Any]:
        """Run one human-paced gameplay cycle (survival -> build -> quest/travel/battle -> economy)."""
        allowed, reason = self.scheduler.can_play()
        if not allowed:
            self.logger.emit("scheduler_paused", reason=reason)
            return {"status": "paused", "reason": reason}

        if allow_idle_skip and self.scheduler.should_skip_tick_naturally():
            self.logger.emit("human_idle_skip", reason="randomized natural skip")
            return {"status": "idle_skip", "reason": "human_like_natural_skip"}

        self.client.login(prefer_browser=True)
        if not self._session_selected:
            self.select_character_for_session()
        char = self._ensure_character()
        self._activate_character(str(char["id"]), char)
        char_id = char["id"]
        full_char = self._hydrate_char(self.client.get_character(char_id))
        level = int(full_char.get("level", 1))
        hp = int(full_char.get("hp", full_char.get("maxHp", 115)))
        max_hp = int(full_char.get("maxHp", 115))
        energy = int(full_char.get("energy", 1000))
        cur_map = str(full_char.get("currentMapId", "LW-H0"))
        attrs = full_char.get("attributes") or {}
        inv = full_char.get("inventory") or []
        inv_counts: dict[str, int] = {}
        for i in inv:
            iid = str(i.get("definitionId") or i.get("itemId") or "")
            if iid:
                inv_counts[iid] = inv_counts.get(iid, 0) + int(i.get("quantity", 0))

        if self._session_error_cleared_char_id != str(char_id):
            self._session_error_cleared_char_id = str(char_id)
            prev_errs = int(self.state.data.get("consecutive_errors") or 0)
            prev_err_msg = self.state.data.get("last_error")
            prev_err_at = self.state.data.get("last_error_at")
            if prev_errs > 0 or bool(prev_err_msg) or bool(prev_err_at):
                self._persist_char_state(
                    full_char,
                    consecutive_errors=0,
                    last_error=None,
                    last_error_at=None,
                    last_error_screenshot=None,
                )
                self.logger.emit(
                    "char_stale_error_cleared_on_session_start",
                    char_id=str(char_id),
                    name=full_char.get("name"),
                    prev_consecutive_errors=prev_errs,
                    prev_last_error=str(prev_err_msg or "")[:160] if prev_err_msg else None,
                )
            else:
                self._persist_char_state(full_char)
        else:
            self._persist_char_state(full_char)
        in_dungeon_did, in_dungeon_cfg = self._find_dungeon_by_map(cur_map)

        # Backoff guard if repeated defeats occurred (conditional reset; never clears encounter blacklist)
        now_ts = int(time.time())
        consec_losses = int(self.state.data.get("consecutive_losses", 0))
        last_loss_at = int(self.state.data.get("last_loss_at") or 0)
        loss_guard_handled_at = int(self.state.data.get("loss_guard_handled_at") or 0)
        loss_reset_s = max(60, int(getattr(self.config.combat, "loss_reset_cooldown_s", 1800)))
        hp_healthy = hp >= int(max(1, max_hp) * self.config.combat.min_hp_ratio_before_fight)

        if consec_losses > 0 and last_loss_at > 0 and (now_ts - last_loss_at) >= loss_reset_s and hp_healthy:
            self.logger.emit(
                "consecutive_losses_cooldown_reset",
                char_id=char_id,
                prev_losses=consec_losses,
                elapsed_s=now_ts - last_loss_at,
            )
            self.state.update(consecutive_losses=0, loss_guard_handled_at=0)
            self._save_active_char_state()
            consec_losses = 0

        if consec_losses >= 2:
            needs_loss_recovery = (
                bool(in_dungeon_did)
                or (not hp_healthy)
                or (loss_guard_handled_at == 0)
                or (last_loss_at > 0 and loss_guard_handled_at < last_loss_at)
            )
            if needs_loss_recovery:
                self.logger.emit(
                    "consecutive_losses_guard",
                    level="WARN",
                    char_id=char_id,
                    losses=consec_losses,
                )
                if in_dungeon_did:
                    left_ok, _ = self._safe_leave_dungeon(char_id, in_dungeon_did, map_id=cur_map)
                    if left_ok:
                        full_char = self._hydrate_char(self.client.get_character(char_id))
                        self._persist_char_state(full_char)
                if not self._find_dungeon_by_map(str(full_char.get("currentMapId") or ""))[0]:
                    cur_hp_now = int(full_char.get("hp", max_hp))
                    cur_max_now = max(1, int(full_char.get("maxHp", max_hp)))
                    if cur_hp_now < int(cur_max_now * 0.95):
                        full_char = self._heal_at_fountain(full_char)
                # Keep consecutive_losses & lost_encounters_until intact until a win or cooldown expiry
                self.state.update(
                    loss_guard_handled_at=now_ts,
                    last_loss_at=(last_loss_at or now_ts),
                )
                self._save_active_char_state()
                return {
                    "status": "recovery",
                    "action": "fountain_after_losses",
                    "reason": "Prevented repeated defeats",
                    "consecutive_losses": consec_losses,
                }

        # Allocate unspent attribute points or free mono-element respec (keep dungeon element while inside;
        # also lift & preserve Vitality smoothly when eligible for Rootglass Max HP target)
        bracket_elem = self.strategy.recommended_element_for_level(level)
        dungeon_elem = (
            self._choose_dungeon_element(in_dungeon_did, in_dungeon_cfg, full_char, fallback_element=bracket_elem)
            if (in_dungeon_did and in_dungeon_cfg)
            else None
        )
        primary_elem = dungeon_elem or bracket_elem
        unspent_pts = int(full_char.get("characterPoints") or 0)
        min_vit_pts = self._compute_dungeon_min_vitality_points(full_char)
        max_vit_ratio = float(getattr(self.config.economy, "dungeon_vitality_respec_max_ratio", 0.45))
        if min_vit_pts > 0 or in_dungeon_did:
            needs_reset, new_attrs = self.strategy.plan_attribute_allocation(
                level,
                attrs,
                unspent_pts,
                target_element=primary_elem,
                min_vitality_points=min_vit_pts,
                max_vitality_ratio=max_vit_ratio,
                preserve_vitality=True,
            )
        else:
            needs_reset, new_attrs = self.strategy.plan_attribute_allocation(
                level, attrs, unspent_pts, target_element=primary_elem
            )
        if new_attrs is not None:
            if needs_reset:
                self.scheduler.sleep_human()
                self.client.reset_attributes(char_id)
            self.scheduler.sleep_human()
            full_char = self._hydrate_char(self.client.set_attributes(char_id, new_attrs))
            attrs = full_char.get("attributes") or new_attrs
            self._persist_char_state(full_char)
            self.logger.emit("attributes_updated", char_id=char_id, reset=needs_reset, element=primary_elem, attributes=new_attrs)

        # Invest all unspent spell points into best mono-element damage spells
        spell_pts = int(full_char.get("spellPoints") or 0)
        for _ in range(min(spell_pts, 10)):
            if spell_pts <= 0:
                break
            up_spell = self.strategy.choose_spell_to_upgrade(
                list(full_char.get("knownSpellIds") or []),
                dict(full_char.get("spellRanks") or {}),
                primary_elem,
                spell_pts,
            )
            if not up_spell:
                break
            self.scheduler.sleep_human()
            try:
                full_char = self._hydrate_char(self.client.upgrade_spell(char_id, up_spell))
                self._persist_char_state(full_char)
                self.logger.emit("spell_upgraded", char_id=char_id, spell_id=up_spell)
                spell_pts = int(full_char.get("spellPoints") or 0)
            except Exception as exc:
                self.logger.emit("spell_upgrade_failed", level="WARN", spell_id=up_spell, error=str(exc))
                break

        # Resume/reconcile any in-progress battle first (crash recovery + V2.7 active-battle reconciliation)
        try:
            active_battle = self.client.get_battle(char_id)
            if active_battle and not self._is_battle_completed(active_battle):
                if self._is_aborted_battle(char_id, active_battle):
                    if in_dungeon_did:
                        # V2.7: Inside dungeon, an active server battle blocks leave_dungeon and dungeon_room;
                        # prioritize reconciling it instead of skipping into "Finish your current battle..." errors!
                        self.logger.emit(
                            "dungeon_aborted_battle_reconciling",
                            level="INFO",
                            char_id=char_id,
                            dungeon=in_dungeon_did,
                            map_id=cur_map,
                            battle_id=active_battle.get("battleId") or active_battle.get("id"),
                            phase=active_battle.get("phase"),
                        )
                    else:
                        self.logger.emit(
                            "aborted_battle_skipped",
                            level="WARN",
                            char_id=char_id,
                            battle_id=active_battle.get("battleId") or active_battle.get("id"),
                            phase=active_battle.get("phase"),
                        )
                        active_battle = None
            if active_battle and not self._is_battle_completed(active_battle):
                active_units = active_battle.get("units") or {}
                own_in_active = resolve_own_player_unit(active_battle, char_id=char_id)
                if self._is_stale_battle_skipped(char_id, active_battle) or (
                    isinstance(active_units, dict) and active_units and own_in_active is None
                ):
                    if not self._is_stale_battle_skipped(char_id, active_battle):
                        self.logger.emit(
                            "stale_active_battle_skipped",
                            level="WARN",
                            char_id=char_id,
                            battle_id=active_battle.get("battleId") or active_battle.get("id"),
                            phase=active_battle.get("phase"),
                            unit_ids=list(active_units.keys())[:8] if isinstance(active_units, dict) else [],
                        )
                        self._mark_stale_battle(char_id, active_battle)
                    return {
                        "status": "recovery",
                        "action": "stale_battle_guard",
                        "reason": "Active battle snapshot does not match character ownership",
                    }
                self.logger.emit("resuming_active_battle", char_id=char_id, phase=active_battle.get("phase"))
                resumed_res = self._reconcile_active_battle(
                    char_id,
                    primary_elem,
                    attrs,
                    active_battle=active_battle,
                    in_dungeon=bool(in_dungeon_did),
                    cur_map=cur_map,
                    priority_monsters=self._dungeon_room_priority_types(cur_map) if in_dungeon_did else None,
                )
                resumed_status = str((resumed_res or {}).get("status") or "").lower()
                if resumed_status == "cleared_on_server":
                    resumed_res = None
                elif resumed_status in ("active_battle_pending", "active_battle_backoff"):
                    return {
                        "status": resumed_status,
                        "action": "active_battle_backoff" if resumed_status == "active_battle_backoff" else "active_battle_reconcile",
                        "server_active": True,
                        "attempts": (resumed_res or {}).get("attempts"),
                        "reason": (resumed_res or {}).get("reason") or "Server battle still active; reconciling safely",
                    }
                elif in_dungeon_did and in_dungeon_cfg and resumed_res is not None:
                    enc_id_res = f"{in_dungeon_did}-{cur_map.lower()}"
                    return self._finalize_dungeon_battle_outcome(
                        char_id, in_dungeon_did, in_dungeon_cfg, cur_map, enc_id_res, resumed_res
                    )
                if resumed_res is not None:
                    resumed_aborted = bool(
                        resumed_res
                        and (
                            resumed_res.get("aborted")
                            or (not self._is_battle_completed(resumed_res))
                        )
                    )
                    if resumed_aborted:
                        if (not in_dungeon_did) and (resumed_res or {}).get("status") != "ownership_mismatch":
                            self._record_overland_encounter_abort(
                                char_id,
                                cur_map,
                                None,
                                battle=resumed_res,
                                reason=str((resumed_res or {}).get("status") or "aborted"),
                            )
                        self.state.update(last_battle_encounter_id=None, last_battle_map_id=None)
                        self._save_active_char_state()
                        if not ((resumed_res or {}).get("surrendered") and self._is_battle_completed(resumed_res)):
                            return {
                                "status": "recovery",
                                "action": "battle_unfinished_guard",
                                "reason": f"Resumed battle did not complete ({(resumed_res or {}).get('status', 'incomplete')})",
                            }
                    elif (not in_dungeon_did) and str(resumed_res.get("winner") or "").lower() == "enemy":
                        self._record_overland_encounter_loss(char_id, cur_map, None, battle=resumed_res)
                        self.state.update(last_battle_encounter_id=None, last_battle_map_id=None)
                        self._save_active_char_state()
                    elif (not in_dungeon_did) and str(resumed_res.get("winner") or "").lower() == "player":
                        self._clear_aborted_encounter_on_win(char_id, cur_map, None, battle=resumed_res)
                        self.state.update(last_battle_encounter_id=None, last_battle_map_id=None)
                        self._save_active_char_state()
                full_char = self._hydrate_char(self.client.get_character(char_id))
                hp = int(full_char.get("hp", max_hp))
                max_hp = int(full_char.get("maxHp", max_hp))
                energy = int(full_char.get("energy", energy))
                cur_map = str(full_char.get("currentMapId", cur_map))
                in_dungeon_did, in_dungeon_cfg = self._find_dungeon_by_map(cur_map)
                inv = full_char.get("inventory") or []
                inv_counts = {}
                for i in inv:
                    iid = str(i.get("definitionId") or i.get("itemId") or "")
                    if iid:
                        inv_counts[iid] = inv_counts.get(iid, 0) + int(i.get("quantity", 0))
                self._persist_char_state(full_char)
        except ApiHttpError as exc:
            if exc.status != 404:
                self.logger.emit("check_active_battle_warn", level="WARN", error=str(exc))
        except Exception:
            pass

        # Zero-death survival check (resolve inventory instance UUID for consumables!)
        # Inside dungeons (no map exits to LW-H0), _execute_dungeon_room handles between-room
        # HP meal healing & safe world.leave_dungeon so we never crash trying to travel to Fountain.
        if not in_dungeon_did:
            if hp <= 0:
                full_char = self._heal_at_fountain(full_char)
                return {"status": "recovery", "action": "heal_fountain", "hp": full_char.get("hp"), "max_hp": full_char.get("maxHp")}

            hp_meal_reserve = 0
            if bool(getattr(self.config.economy, "enable_dungeon_farm", True)) and level >= 14:
                rg_def = (self._dungeon_defs() or {}).get("rootglass") or {}
                rg_exp = str(rg_def.get("expeditionQuest") or "")
                rg_qkey = str(rg_def.get("questKey") or "")
                rg_keys = tuple(str(k) for k in (rg_def.get("keys") or []) if str(k))
                rg_in_inv, rg_in_bank, _ = self._dungeon_key_status(full_char, "rootglass", rg_keys)
                if (
                    rg_in_inv
                    or rg_in_bank
                    or (rg_qkey and self._quest_status(full_char, rg_qkey) == "complete")
                    or (rg_exp and self._quest_status(full_char, rg_exp) in ("active", "available"))
                ):
                    hp_meal_reserve = int(getattr(self.config.economy, "dungeon_min_hp_meals", 14) or 14)

            surv = self.strategy.evaluate_survival(
                hp, max_hp, energy, level, cur_map, inv_counts, hp_meal_reserve=hp_meal_reserve
            )
            if surv.action in ("eat_hp_meal", "eat_energy_meal") and surv.item_id:
                meal_inst = next(
                    (
                        i for i in inv
                        if (i.get("definitionId") or i.get("itemId")) == surv.item_id
                        and int(i.get("quantity", 0)) > 0
                        and i.get("id")
                    ),
                    None,
                )
                consumed = False
                if meal_inst:
                    self.scheduler.sleep_human()
                    try:
                        full_char = self._hydrate_char(self.client.use_consumable(char_id, str(meal_inst["id"])))
                        hp = int(full_char.get("hp", hp))
                        max_hp = int(full_char.get("maxHp", max_hp))
                        energy = int(full_char.get("energy", energy))
                        self._persist_char_state(full_char)
                        self.logger.emit("consumable_used", item_id=surv.item_id, instance_id=meal_inst["id"], reason=surv.reason)
                        consumed = True
                    except Exception as exc:
                        self.logger.emit("consumable_use_failed", level="WARN", item_id=surv.item_id, error=str(exc))
                # If meal failed or HP is still below safe fight threshold, recover at Fountain instead of risking death
                if (not consumed or hp / max(1, max_hp) < self.config.combat.min_hp_ratio_before_fight) and surv.action == "eat_hp_meal":
                    full_char = self._heal_at_fountain(full_char)
                    return {"status": "recovery", "action": "heal_fountain", "hp": full_char.get("hp"), "max_hp": full_char.get("maxHp")}
                if (not consumed or energy < self.config.combat.min_energy_to_fight) and surv.action == "eat_energy_meal":
                    return {"status": "recovery", "action": "rest_energy", "reason": "Energy still below buffer after meal check"}
            elif surv.action == "heal_fountain":
                full_char = self._heal_at_fountain(full_char)
                return {"status": "recovery", "action": "heal_fountain", "hp": full_char.get("hp"), "max_hp": full_char.get("maxHp")}
            elif surv.action == "rest_energy":
                self.logger.emit("survival_hold", action=surv.action, reason=surv.reason)
                return {"status": "recovery", "action": surv.action, "reason": surv.reason}

        # Town Hub batcher: opportunistic in LW-H0 or proactive trip when thresholds/needs met
        town_res = self._maybe_town_hub(full_char, primary_elem)
        if town_res:
            self.logger.emit("town_hub_routine", char_id=char_id, **town_res)
            full_char = self._hydrate_char(self.client.get_character(char_id))
            level = int(full_char.get("level", level))
            hp = int(full_char.get("hp", full_char.get("maxHp", max_hp)))
            max_hp = int(full_char.get("maxHp", max_hp))
            energy = int(full_char.get("energy", energy))
            cur_map = str(full_char.get("currentMapId", cur_map))
            attrs = full_char.get("attributes") or attrs
            inv = full_char.get("inventory") or []
            self._persist_char_state(full_char)

        # Fetch world snapshot & decide next play-loop action
        world = self.client.get_world(char_id)
        if isinstance(world.get("character"), dict):
            full_char = self._hydrate_char(world["character"])
            level = int(full_char.get("level", level))
            hp = int(full_char.get("hp", full_char.get("maxHp", max_hp)))
            max_hp = int(full_char.get("maxHp", max_hp))
            energy = int(full_char.get("energy", energy))
            cur_map = str(full_char.get("currentMapId", cur_map))
            attrs = full_char.get("attributes") or attrs
            inv = full_char.get("inventory") or inv

        full_char = self._apply_live_encounters_to_char(full_char)
        blacklisted_keys = self._active_lost_encounter_keys()
        exclude_ids = self._active_too_far_skips()
        consec_losses_now = int(self.state.data.get("consecutive_losses", 0))
        blocked_quests_map = self._active_blocked_quests(blacklisted_keys=blacklisted_keys)
        blocked_hunt_targets = self._active_blocked_hunt_targets(blacklisted_keys=blacklisted_keys)
        excluded_node_ids = self._active_node_cooldown_ids(char_id, cur_map)
        blocked_gather_maps = self._active_blocked_gather_maps()
        newly_blocked_quests: list[dict[str, Any]] = []
        unblocked_quests: list[str] = []

        plan = self._plan_dungeon_action(full_char, world)
        if plan is None:
            plan = self.strategy.plan_next_action(
                full_char,
                world,
                primary_element=primary_elem,
                blacklisted_keys=blacklisted_keys,
                exclude_ids=exclude_ids,
                consecutive_losses=consec_losses_now,
                blocked_quest_ids=set(blocked_quests_map.keys()),
                blocked_targets=blocked_hunt_targets,
                excluded_entity_ids=excluded_node_ids,
                blocked_gather_maps=blocked_gather_maps,
                blocked_quests_out=newly_blocked_quests,
                unblocked_quests_out=unblocked_quests,
            )

        for uqid in unblocked_quests:
            self._clear_quest_blocked(uqid)
            blocked_quests_map.pop(uqid, None)

        freshly_blocked_ids: list[str] = []
        for bq in newly_blocked_quests:
            bqid = str(bq.get("quest_id") or "")
            if not bqid:
                continue
            was_blocked = bqid in blocked_quests_map
            until_ts = self._mark_quest_blocked(
                char_id,
                bqid,
                str(bq.get("map_id") or cur_map),
                str(bq.get("monster_id") or ""),
                str(bq.get("reason") or "no_safe_encounter_available"),
                blacklisted_keys=blacklisted_keys,
            )
            blocked_quests_map[bqid] = until_ts
            if not was_blocked:
                freshly_blocked_ids.append(bqid)

        # Anti-stuck guard: prevent repeating the exact same non-progressing quest step forever
        if plan.kind not in ("hunt", "quest_kill", "dungeon_room", "dungeon_enter", "idle"):
            q_prog = json.dumps(full_char.get("questProgress") or [], sort_keys=False)
            extra_prog: Any = None
            if plan.kind == "quest_harvest" and plan.resource_id:
                res_qty = sum(
                    int(i.get("quantity") if i.get("quantity") is not None else 1)
                    for i in (full_char.get("inventory") or [])
                    if not i.get("equipped") and str(i.get("definitionId") or i.get("itemId") or "") == str(plan.resource_id)
                )
                spec = self.catalog.resource_spec(plan.resource_id) or {}
                prof_id = str(spec.get("professionId") or "")
                prof_sig = None
                for p in (full_char.get("professions") or []):
                    if isinstance(p, dict) and str(p.get("id") or "") == prof_id:
                        prof_sig = (int(p.get("level") or 1), int(p.get("xp") or 0))
                        break
                extra_prog = (res_qty, prof_sig)
            step_sig = (plan.kind, plan.quest_id, plan.entity_id, plan.target_map_id, q_prog, extra_prog)
            if step_sig == self._last_quest_step_sig:
                self._same_quest_step_count += 1
            else:
                self._last_quest_step_sig = step_sig
                self._same_quest_step_count = 1
            if self._same_quest_step_count >= 3:
                hunt = self.strategy.choose_hunting_spot(
                    level,
                    cur_map,
                    primary_elem,
                    char=full_char,
                    blacklisted_keys=blacklisted_keys,
                    exclude_ids=exclude_ids,
                    consecutive_losses=consec_losses_now,
                    blocked_targets=blocked_hunt_targets,
                    allow_unsafe_fallback=False,
                )
                if hunt is not None:
                    self.logger.emit(
                        "quest_action_stuck_fallback",
                        level="WARN",
                        char_id=char_id,
                        stuck_kind=plan.kind,
                        quest_id=plan.quest_id,
                        fallback_map=hunt.target_map_id,
                    )
                    plan = ActionPlan(
                        kind="hunt",
                        target_map_id=hunt.target_map_id,
                        monster_id=hunt.target_monster_id,
                        reason=f"Fallback hunt after repeated non-progressing {plan.kind} ({plan.quest_id})",
                    )
                else:
                    plan = ActionPlan(
                        kind="idle",
                        target_map_id=cur_map,
                        reason=f"No safe fallback after repeated non-progressing {plan.kind} ({plan.quest_id})",
                    )
                self._same_quest_step_count = 0
        else:
            self._last_quest_step_sig = ()
            self._same_quest_step_count = 0

        # Dungeon HP meal prep: when no active quest is pending (plan is routine hunt) and Rootglass
        # is only waiting on HP meals, proactively gather silverfin / hunt dewcap / cook silverfin_chowder.
        if plan.kind == "hunt":
            prep_plan = self._plan_dungeon_prep_action(
                full_char,
                world,
                blacklisted_keys=blacklisted_keys,
                exclude_ids=exclude_ids,
                consecutive_losses=consec_losses_now,
                blocked_targets=blocked_hunt_targets,
            )
            if prep_plan is not None:
                plan = prep_plan

        # Opportunistic gather: when the next step would be a routine hunt (or idle fallback), grab a nearby node
        if plan.kind == "hunt":
            gather_plan = self._maybe_opportunistic_gather(full_char, world)
            if gather_plan is not None:
                plan = gather_plan
        elif plan.kind == "idle":
            gather_plan = self._maybe_opportunistic_gather(full_char, world, ignore_cooldown=True)
            if gather_plan is not None:
                plan = gather_plan

        if plan.kind == "idle":
            throttled = self._emit_idle_no_safe_action_throttled(
                char_id,
                cur_map,
                plan.reason,
                set(blocked_quests_map.keys()),
                blacklisted_keys,
                blocked_hunt_targets=blocked_hunt_targets,
                blocked_gather_maps=blocked_gather_maps,
                node_cooldown_count=len(excluded_node_ids),
            )
            return {
                "status": "idle",
                "action": "idle_no_safe_action",
                "character": full_char.get("name"),
                "level": level,
                "map": cur_map,
                "plan_kind": "idle",
                "reason": plan.reason,
                "blocked_quests": sorted(blocked_quests_map.keys()),
                "throttled": throttled,
                "battle_fought": False,
            }

        # Clear idle throttle once we resume a real productive action
        self._last_idle_log_sig = None
        if freshly_blocked_ids:
            self.logger.emit(
                "fallback_plan_selected",
                char_id=char_id,
                blocked_quests=freshly_blocked_ids,
                fallback_kind=plan.kind,
                fallback_quest_id=plan.quest_id,
                target_map=plan.target_map_id,
                monster_id=plan.monster_id,
                reason=plan.reason,
            )

        self.logger.emit(
            "cycle_plan",
            char_id=char_id,
            char_level=level,
            map_id=cur_map,
            plan_kind=plan.kind,
            quest_id=plan.quest_id,
            target_map=plan.target_map_id,
            monster_id=plan.monster_id,
            entity_id=plan.entity_id,
            reason=plan.reason,
        )

        # Guard against initiating a new combat/dungeon action after rest window starts
        if plan.kind in ("quest_kill", "hunt", "dungeon_enter") and not self.scheduler.is_within_active_hours():
            reason = self.scheduler.outside_active_hours_reason()
            self.logger.emit("scheduler_paused", reason=reason, blocked_action=plan.kind)
            return {"status": "paused", "reason": reason, "battle_fought": False}

        # Execute travel / quest / interact / battle step
        outcome = self._execute_action_plan(full_char, plan, primary_elem, attrs, world=world)
        if outcome.get("status") == "paused_outside_active_hours":
            return {
                "status": "paused",
                "reason": str(outcome.get("reason") or self.scheduler.outside_active_hours_reason()),
                "battle_fought": False,
            }

        # Post-execution fallback: if an NPC/entity was unreachable (No path), defer quest on short per-char cooldown
        # (never abandoning the quest!) and attempt at most 1 safe fallback action.
        if outcome.get("status") == "entity_unreachable":
            err_detail = str(outcome.get("error") or "No path reaches that cell.")
            if plan.quest_id:
                until_ts = self._mark_quest_blocked(
                    char_id,
                    plan.quest_id,
                    plan.target_map_id,
                    str(plan.monster_id or ""),
                    "npc_unreachable",
                    cooldown_s=int(getattr(self.config.combat, "npc_unreachable_cooldown_s", 300)),
                )
                blocked_quests_map[plan.quest_id] = until_ts
                self.logger.emit(
                    "quest_entity_unreachable_skipped",
                    level="WARN",
                    char_id=char_id,
                    plan_kind=plan.kind,
                    quest_id=plan.quest_id,
                    entity_id=plan.entity_id,
                    map_id=plan.target_map_id,
                    until=until_ts,
                    error=err_detail,
                )
            refreshed_world_fb = None
            try:
                refreshed_world_fb = self.client.get_world(char_id)
            except Exception:
                refreshed_world_fb = None
            if isinstance(refreshed_world_fb, dict) and isinstance(refreshed_world_fb.get("character"), dict):
                full_char = self._hydrate_char(refreshed_world_fb["character"])
                world = refreshed_world_fb
            else:
                full_char = self._hydrate_char(self.client.get_character(char_id))
            full_char = self._apply_live_encounters_to_char(full_char)
            cur_map = str(full_char.get("currentMapId", cur_map))

            plan2 = self.strategy.plan_next_action(
                full_char,
                world,
                primary_element=primary_elem,
                blacklisted_keys=self._active_lost_encounter_keys(),
                exclude_ids=self._active_too_far_skips(),
                consecutive_losses=int(self.state.data.get("consecutive_losses", 0)),
                blocked_quest_ids=set(blocked_quests_map.keys()),
                blocked_targets=blocked_hunt_targets,
                excluded_entity_ids=self._active_node_cooldown_ids(char_id, cur_map),
                blocked_gather_maps=self._active_blocked_gather_maps(),
            )
            if plan2.kind == "idle":
                gather_fb = self._maybe_opportunistic_gather(full_char, world, ignore_cooldown=True)
                if gather_fb is not None:
                    plan2 = gather_fb

            same_failed_target = (
                plan2.kind == plan.kind
                and plan2.quest_id == plan.quest_id
                and plan2.entity_id == plan.entity_id
            )
            if plan2.kind == "idle" or same_failed_target:
                err_count = int(self.state.data.get("consecutive_errors", 0)) + 1
                self._persist_char_state(full_char, consecutive_errors=err_count, last_error=err_detail)
                throttled = self._emit_idle_no_safe_action_throttled(
                    char_id,
                    cur_map,
                    plan2.reason,
                    set(blocked_quests_map.keys()),
                    self._active_lost_encounter_keys(),
                    blocked_hunt_targets=blocked_hunt_targets,
                    blocked_gather_maps=self._active_blocked_gather_maps(),
                    node_cooldown_count=len(self._active_node_cooldown_ids(char_id, cur_map)),
                )
                return {
                    "status": "idle",
                    "action": "idle_no_safe_action",
                    "character": full_char.get("name"),
                    "level": int(full_char.get("level", level)),
                    "map": cur_map,
                    "plan_kind": "idle",
                    "reason": plan2.reason,
                    "blocked_quests": sorted(blocked_quests_map.keys()),
                    "throttled": throttled,
                    "battle_fought": False,
                }

            self.logger.emit(
                "fallback_plan_selected",
                char_id=char_id,
                blocked_quests=sorted(blocked_quests_map.keys()),
                fallback_kind=plan2.kind,
                fallback_quest_id=plan2.quest_id,
                target_map=plan2.target_map_id,
                monster_id=plan2.monster_id,
                reason=plan2.reason,
            )
            self.logger.emit(
                "cycle_plan",
                char_id=char_id,
                char_level=int(full_char.get("level", level)),
                map_id=cur_map,
                plan_kind=plan2.kind,
                quest_id=plan2.quest_id,
                target_map=plan2.target_map_id,
                monster_id=plan2.monster_id,
                entity_id=plan2.entity_id,
                reason=plan2.reason,
            )
            plan = plan2
            outcome = self._execute_action_plan(full_char, plan, primary_elem, attrs, world=world)
            if outcome.get("status") == "paused_outside_active_hours":
                return {
                    "status": "paused",
                    "reason": str(outcome.get("reason") or self.scheduler.outside_active_hours_reason()),
                    "battle_fought": False,
                }

        # Post-execution fallback: if a combat plan discovered no safe encounter on arrival,
        # record the block in per-char state and immediately attempt at most 1 safe fallback plan.
        if outcome.get("status") == "waiting_respawn" and plan.kind in ("quest_kill", "hunt"):
            if not self.scheduler.is_within_active_hours():
                reason = self.scheduler.outside_active_hours_reason()
                self.logger.emit("scheduler_paused", reason=reason, blocked_action="fallback_plan")
                return {"status": "paused", "reason": reason, "battle_fought": False}
            fb_reason = str(outcome.get("block_reason") or "no_safe_encounter_available")
            if plan.kind == "quest_kill" and plan.quest_id:
                until_ts = self._mark_quest_blocked(
                    char_id,
                    plan.quest_id,
                    plan.target_map_id,
                    str(plan.monster_id or ""),
                    fb_reason,
                    blacklisted_keys=blacklisted_keys,
                )
                blocked_quests_map[plan.quest_id] = until_ts
            if plan.monster_id:
                self._mark_hunt_target_blocked(
                    plan.target_map_id,
                    plan.monster_id,
                    blacklisted_keys=blacklisted_keys,
                )
                blocked_hunt_targets.add((plan.target_map_id, plan.monster_id))

            refreshed_world_fb = None
            try:
                refreshed_world_fb = self.client.get_world(char_id)
            except Exception:
                refreshed_world_fb = None
            if isinstance(refreshed_world_fb, dict) and isinstance(refreshed_world_fb.get("character"), dict):
                full_char = self._hydrate_char(refreshed_world_fb["character"])
                world = refreshed_world_fb
            else:
                full_char = self._hydrate_char(self.client.get_character(char_id))
            full_char = self._apply_live_encounters_to_char(full_char)
            cur_map = str(full_char.get("currentMapId", cur_map))

            plan2 = self.strategy.plan_next_action(
                full_char,
                world,
                primary_element=primary_elem,
                blacklisted_keys=self._active_lost_encounter_keys(),
                exclude_ids=self._active_too_far_skips(),
                consecutive_losses=int(self.state.data.get("consecutive_losses", 0)),
                blocked_quest_ids=set(blocked_quests_map.keys()),
                blocked_targets=blocked_hunt_targets,
                excluded_entity_ids=self._active_node_cooldown_ids(char_id, cur_map),
                blocked_gather_maps=self._active_blocked_gather_maps(),
            )
            if plan2.kind == "idle":
                gather_fb = self._maybe_opportunistic_gather(full_char, world, ignore_cooldown=True)
                if gather_fb is not None:
                    plan2 = gather_fb

            same_failed_target = (
                plan2.kind == plan.kind
                and plan2.quest_id == plan.quest_id
                and plan2.target_map_id == plan.target_map_id
                and plan2.monster_id == plan.monster_id
            )
            if plan2.kind == "idle" or same_failed_target:
                throttled = self._emit_idle_no_safe_action_throttled(
                    char_id,
                    cur_map,
                    plan2.reason,
                    set(blocked_quests_map.keys()),
                    self._active_lost_encounter_keys(),
                    blocked_hunt_targets=blocked_hunt_targets,
                    blocked_gather_maps=self._active_blocked_gather_maps(),
                    node_cooldown_count=len(self._active_node_cooldown_ids(char_id, cur_map)),
                )
                return {
                    "status": "idle",
                    "action": "idle_no_safe_action",
                    "character": full_char.get("name"),
                    "level": int(full_char.get("level", level)),
                    "map": cur_map,
                    "plan_kind": "idle",
                    "reason": plan2.reason,
                    "blocked_quests": sorted(blocked_quests_map.keys()),
                    "throttled": throttled,
                    "battle_fought": False,
                }

            self.logger.emit(
                "fallback_plan_selected",
                char_id=char_id,
                blocked_quests=sorted(blocked_quests_map.keys()),
                fallback_kind=plan2.kind,
                fallback_quest_id=plan2.quest_id,
                target_map=plan2.target_map_id,
                monster_id=plan2.monster_id,
                reason=plan2.reason,
            )
            self.logger.emit(
                "cycle_plan",
                char_id=char_id,
                char_level=int(full_char.get("level", level)),
                map_id=cur_map,
                plan_kind=plan2.kind,
                quest_id=plan2.quest_id,
                target_map=plan2.target_map_id,
                monster_id=plan2.monster_id,
                entity_id=plan2.entity_id,
                reason=plan2.reason,
            )
            plan = plan2
            outcome = self._execute_action_plan(full_char, plan, primary_elem, attrs, world=world)
            if outcome.get("status") == "paused_outside_active_hours":
                return {
                    "status": "paused",
                    "reason": str(outcome.get("reason") or self.scheduler.outside_active_hours_reason()),
                    "battle_fought": False,
                }
            if outcome.get("status") == "waiting_respawn" and plan.kind in ("quest_kill", "hunt"):
                if plan.kind == "quest_kill" and plan.quest_id:
                    self._mark_quest_blocked(
                        char_id,
                        plan.quest_id,
                        plan.target_map_id,
                        str(plan.monster_id or ""),
                        str(outcome.get("block_reason") or "no_safe_encounter_available"),
                        blacklisted_keys=self._active_lost_encounter_keys(),
                    )
                if plan.monster_id:
                    self._mark_hunt_target_blocked(
                        plan.target_map_id,
                        plan.monster_id,
                        blacklisted_keys=self._active_lost_encounter_keys(),
                    )

        # V3.1 Post-execution fallback: if a gather node was contested ("Another Tracebearer...") or
        # the gather map was depleted, immediately try at most 1 alternative node/map/action in-cycle.
        if outcome.get("status") == "node_unavailable" and plan.kind == "gather":
            refreshed_world_g = None
            try:
                refreshed_world_g = self.client.get_world(char_id)
            except Exception:
                refreshed_world_g = None
            if isinstance(refreshed_world_g, dict) and isinstance(refreshed_world_g.get("character"), dict):
                full_char = self._hydrate_char(refreshed_world_g["character"])
                world = refreshed_world_g
            else:
                try:
                    full_char = self._hydrate_char(self.client.get_character(char_id))
                except Exception:
                    pass
            full_char = self._apply_live_encounters_to_char(full_char)
            cur_map = str(full_char.get("currentMapId", cur_map))
            plan2 = self.strategy.plan_next_action(
                full_char,
                world,
                primary_element=primary_elem,
                blacklisted_keys=self._active_lost_encounter_keys(),
                exclude_ids=self._active_too_far_skips(),
                consecutive_losses=int(self.state.data.get("consecutive_losses", 0)),
                blocked_quest_ids=set(blocked_quests_map.keys()),
                blocked_targets=blocked_hunt_targets,
                excluded_entity_ids=self._active_node_cooldown_ids(char_id, cur_map),
                blocked_gather_maps=self._active_blocked_gather_maps(),
            )
            same_failed_node = (
                plan2.kind == "gather"
                and plan2.target_map_id == plan.target_map_id
                and plan2.entity_id == plan.entity_id
            )
            if plan2.kind != "idle" and not same_failed_node:
                if plan2.kind not in ("quest_kill", "hunt", "dungeon_enter") or self.scheduler.is_within_active_hours():
                    self.logger.emit(
                        "fallback_plan_selected",
                        char_id=char_id,
                        blocked_quests=sorted(blocked_quests_map.keys()),
                        fallback_kind=plan2.kind,
                        fallback_quest_id=plan2.quest_id,
                        target_map=plan2.target_map_id,
                        monster_id=plan2.monster_id,
                        reason=f"Contested/depleted node retry -> {plan2.reason}",
                    )
                    self.logger.emit(
                        "cycle_plan",
                        char_id=char_id,
                        char_level=int(full_char.get("level", level)),
                        map_id=cur_map,
                        plan_kind=plan2.kind,
                        quest_id=plan2.quest_id,
                        target_map=plan2.target_map_id,
                        monster_id=plan2.monster_id,
                        entity_id=plan2.entity_id,
                        reason=plan2.reason,
                    )
                    plan = plan2
                    outcome = self._execute_action_plan(full_char, plan, primary_elem, attrs, world=world)
                    if outcome.get("status") == "paused_outside_active_hours":
                        return {
                            "status": "paused",
                            "reason": str(outcome.get("reason") or self.scheduler.outside_active_hours_reason()),
                            "battle_fought": False,
                        }

        # V2.7: Propagate active_battle_pending / active_battle_backoff directly without inventory/achievement side effects
        if str(outcome.get("status") or "").lower() in ("active_battle_pending", "active_battle_backoff"):
            st_active = str(outcome.get("status")).lower()
            return {
                "status": st_active,
                "action": "active_battle_backoff" if st_active == "active_battle_backoff" else "active_battle_reconcile",
                "server_active": True,
                "attempts": outcome.get("attempts"),
                "character": full_char.get("name"),
                "level": int(full_char.get("level", level)),
                "map": cur_map,
                "plan_kind": plan.kind,
                "outcome": outcome,
            }

        # Refresh character and optimize inventory & gold
        full_char = self._hydrate_char(self.client.get_character(char_id))
        if outcome.get("status") in ("too_far_skipped", "entity_unreachable"):
            self._persist_char_state(full_char)
        else:
            self._persist_char_state(
                full_char,
                consecutive_errors=0,
                last_error=None,
                last_error_screenshot=None,
            )
        self._optimize_inventory_and_gold(full_char, primary_elem)

        # Claim any achievements that became ready (e.g. first_craft, profession milestones)
        claimed_achievements = self._claim_ready_achievements(char_id, full_char)
        if claimed_achievements:
            full_char = self._hydrate_char(self.client.get_character(char_id))
            self._persist_char_state(full_char)

        # Occasional random human-like side action (e.g., inspect recipes)
        if self.scheduler.should_do_random_side_action():
            self.scheduler.sleep_human()
            try:
                self.client.get_recipes(char_id)
                self.logger.emit("human_side_action", action="check_recipes")
            except Exception:
                pass

        return {
            "status": "ok",
            "character": full_char.get("name"),
            "level": int(full_char.get("level", level)),
            "xp": int(full_char.get("xp", 0)),
            "gold": int(full_char.get("gold", 0)),
            "hp": int(full_char.get("hp", 0)),
            "max_hp": int(full_char.get("maxHp", max_hp)),
            "energy": int(full_char.get("energy", energy)),
            "map": str(full_char.get("currentMapId", cur_map)),
            "plan_kind": plan.kind,
            "quest_id": plan.quest_id,
            "target_map": plan.target_map_id,
            "outcome": outcome,
        }

    def _reset_session_context(self) -> None:
        """Reset per-session ephemeral state before starting a fresh session in --day-loop."""
        self._session_selected = False
        self._session_char_id = None
        self._session_char_entry = None
        self._session_error_cleared_char_id = None
        self._craft_session_gold_spent = 0
        self._active_battle_backoff_streak = 0
        self._blocked_gather_maps_until.clear()

    def _sleep_interruptible(
        self,
        seconds: float,
        *,
        stop_event: Optional[threading.Event] = None,
        sleeper: Optional[Callable[[float], None]] = None,
    ) -> bool:
        """Sleep for `seconds`; return False if interrupted by `stop_event`, True otherwise."""
        if seconds <= 0.0:
            return not (stop_event is not None and stop_event.is_set())
        if sleeper is not None:
            sleeper(seconds)
            return not (stop_event is not None and stop_event.is_set())
        if stop_event is not None:
            return not stop_event.wait(timeout=seconds)
        time.sleep(seconds)
        return True

    @staticmethod
    def _classify_session_transient_error(exc: Exception) -> tuple[str, bool]:
        """Classify a session transient error into `(error_kind, is_self_recovering)`.

        Known self-recovering world transient errors (e.g. creature group still reforming,
        temporary movement/cooldown/busy hiccups) return `is_self_recovering=True` so isolated
        first occurrences log at INFO rather than noisy WARN. Real API/network/path/battle
        errors return `is_self_recovering=False` and remain WARN.
        """
        if isinstance(exc, ColyseusCommandError):
            msg_low = str(exc).lower()
            if "reforming" in msg_low:
                return "creature_reforming", True
            if any(
                tok in msg_low
                for tok in (
                    "still moving",
                    "is moving",
                    "cooldown",
                    "move closer",
                    "too far",
                    "busy",
                    "in progress",
                    "try again",
                )
            ):
                return "world_transient_cooldown", True
            return "colyseus_other", False
        if isinstance(exc, ApiHttpError):
            return f"api_http_{exc.status}", False
        return type(exc).__name__.lower(), False

    def _record_session_transient_and_level(
        self,
        exc: Exception,
        *,
        attempt: int,
        consecutive_errors: int,
        err_limit: int = 3,
        now_mono: Optional[float] = None,
    ) -> tuple[str, str, int]:
        """Track transient occurrences in a rolling 10m window per (char_id, error_kind) and pick level.

        Returns `(level, error_kind, recent_count_10m)`.
        Escalates to WARN if error is not known self-recovering, attempt>=2, attempt>=err_limit,
        consecutive_errors>=2, or same error_kind repeated >=3 times within 10 minutes.
        """
        error_kind, self_recovering = self._classify_session_transient_error(exc)
        char_key = str(self._active_char_id or self.state.data.get("active_character_id") or "")
        now = time.monotonic() if now_mono is None else float(now_mono)
        cutoff = now - self.TRANSIENT_WARN_WINDOW_S
        key = (char_key, error_kind)
        hist = [ts for ts in self._transient_error_history.get(key, ()) if ts >= cutoff]
        hist.append(now)
        self._transient_error_history[key] = hist
        recent_count = len(hist)

        if (
            not self_recovering
            or attempt >= 2
            or attempt >= max(1, int(err_limit))
            or consecutive_errors >= 2
            or recent_count >= self.TRANSIENT_WARN_REPEAT_THRESHOLD
        ):
            return "WARN", error_kind, recent_count
        return "INFO", error_kind, recent_count

    def run_session_loop(
        self,
        *,
        allow_idle_skip: bool = True,
        max_transient_errors: int = 3,
        stop_event: Optional[threading.Event] = None,
        sleeper: Optional[Callable[[float], None]] = None,
    ) -> tuple[int, dict[str, Any]]:
        """Run a full human-paced session until duration ends or guarded graceful stop.

        Never crashes with exit 1 on path/interact/transient errors or unexpected in-session runtime errors:
        clears active session state, records a valid break_until respecting active hours (07:10-02:10 VN),
        emits `session_ended`, and returns `(0, payload)`. Fatal auth/config blockers still propagate.
        """
        cycles = 0
        session_transient_errors = 0
        err_limit = max(1, int(max_transient_errors))

        # Respect prior consecutive_errors with a bounded startup backoff (only if within active window)
        prior_errs = int(self.state.data.get("consecutive_errors", 0))
        if prior_errs > 0:
            allowed_pre, _ = self.scheduler.can_play(mutate=False)
            if allowed_pre:
                backoff_s = self.scheduler.clamp_delay_to_active_window(
                    min(60.0, 2.0 * (2 ** min(prior_errs - 1, 5)))
                )
                if backoff_s > 0.0:
                    self.logger.emit(
                        "error_backoff_sleep", level="WARN", consecutive_errors=prior_errs, backoff_s=backoff_s
                    )
                    if not self._sleep_interruptible(backoff_s, stop_event=stop_event, sleeper=sleeper):
                        self.logger.emit("session_ended", reason="stop_requested", cycles=cycles)
                        return 0, {"status": "session_ended", "reason": "stop_requested", "cycles": cycles}

        while True:
            if stop_event is not None and stop_event.is_set():
                self.logger.emit("session_ended", reason="stop_requested", cycles=cycles)
                return 0, {"status": "session_ended", "reason": "stop_requested", "cycles": cycles}
            allowed, reason = self.scheduler.can_play()
            if not allowed:
                extra: dict[str, Any] = {}
                if self.scheduler.state.break_until > 0:
                    extra["break_until"] = self.scheduler.state.break_until
                self.logger.emit("session_ended", reason=reason, cycles=cycles, **extra)
                return 0, {"status": "session_ended", "reason": reason, "cycles": cycles, **extra}
            try:
                res = self.run_single_cycle(allow_idle_skip=allow_idle_skip)
                session_transient_errors = 0
            except (TurnstileRegistrationBlocker, WalletTurnstileRegistrationBlocker, PermissionError, FileNotFoundError):
                raise
            except (ApiHttpError, ColyseusCommandError, urllib.error.URLError, TimeoutError, OSError) as exc:
                # Re-raise fatal auth failures (401/403 after refresh) to existing error flow
                if isinstance(exc, ApiHttpError) and exc.status in (401, 403):
                    raise
                # Non-retryable 4xx API errors (other than 408/429) end the session gracefully instead of tight retry
                if isinstance(exc, ApiHttpError) and exc.status not in (408, 429, 500, 502, 503, 504):
                    err_count = int(self.state.data.get("consecutive_errors", 0)) + 1
                    self.state.update(consecutive_errors=err_count, last_error=str(exc))
                    self._save_active_char_state()
                    self.logger.emit("cycle_error", level="ERROR", error=str(exc), screenshot=None)
                    brk = self.scheduler.end_session_with_break()
                    self.logger.emit(
                        "session_ended",
                        reason="api_error_graceful_end",
                        error=str(exc),
                        cycles=cycles,
                        consecutive_errors=err_count,
                        break_until=brk["break_until"],
                        break_seconds=brk["break_seconds"],
                    )
                    return 0, {
                        "status": "session_ended",
                        "reason": "api_error_graceful_end",
                        "error": str(exc),
                        "cycles": cycles,
                        "break_until": brk["break_until"],
                        "break_seconds": brk["break_seconds"],
                    }

                session_transient_errors += 1
                err_count = int(self.state.data.get("consecutive_errors", 0)) + 1
                self.state.update(consecutive_errors=err_count, last_error=str(exc))
                self._save_active_char_state()
                transient_level, transient_kind, recent_count_10m = self._record_session_transient_and_level(
                    exc,
                    attempt=session_transient_errors,
                    consecutive_errors=err_count,
                    err_limit=err_limit,
                )
                self.logger.emit(
                    "session_transient_error",
                    level=transient_level,
                    attempt=session_transient_errors,
                    consecutive_errors=err_count,
                    error_kind=transient_kind,
                    recent_count_10m=recent_count_10m,
                    error=str(exc),
                )
                if session_transient_errors >= err_limit:
                    brk = self.scheduler.end_session_with_break()
                    self.logger.emit(
                        "session_ended",
                        reason="transient_error_threshold",
                        error=str(exc),
                        cycles=cycles,
                        consecutive_errors=err_count,
                        break_until=brk["break_until"],
                        break_seconds=brk["break_seconds"],
                    )
                    return 0, {
                        "status": "session_ended",
                        "reason": "transient_error_threshold",
                        "error": str(exc),
                        "cycles": cycles,
                        "consecutive_errors": err_count,
                        "break_until": brk["break_until"],
                        "break_seconds": brk["break_seconds"],
                    }
                retry_sleep = self.scheduler.clamp_delay_to_active_window(
                    min(30.0, 3.0 * (2 ** (session_transient_errors - 1)))
                )
                if retry_sleep > 0.0:
                    if not self._sleep_interruptible(retry_sleep, stop_event=stop_event, sleeper=sleeper):
                        self.logger.emit("session_ended", reason="stop_requested", cycles=cycles)
                        return 0, {"status": "session_ended", "reason": "stop_requested", "cycles": cycles}
                continue
            except Exception as exc:
                shot = self.client.capture_error_screenshot("error")
                err_count = int(self.state.data.get("consecutive_errors", 0)) + 1
                self.logger.emit(
                    "cycle_error",
                    level="ERROR",
                    error=str(exc),
                    screenshot=str(shot) if shot else None,
                )
                self.state.update(
                    consecutive_errors=err_count,
                    last_error=str(exc),
                    last_error_screenshot=str(shot) if shot else None,
                )
                self._save_active_char_state()
                brk = self.scheduler.end_session_with_break()
                self.logger.emit(
                    "session_ended",
                    reason="unexpected_session_error",
                    error=str(exc),
                    cycles=cycles,
                    consecutive_errors=err_count,
                    break_until=brk["break_until"],
                    break_seconds=brk["break_seconds"],
                )
                return 0, {
                    "status": "session_ended",
                    "reason": "unexpected_session_error",
                    "error": str(exc),
                    "cycles": cycles,
                    "consecutive_errors": err_count,
                    "break_until": brk["break_until"],
                    "break_seconds": brk["break_seconds"],
                }

            cycles += 1
            res_status = str(res.get("status") or "").lower()
            if res_status == "active_battle_pending":
                self._active_battle_backoff_streak = 0
                pending_sleep = self.scheduler.clamp_delay_to_active_window(
                    min(8.0, 2.0 * max(1, int(res.get("attempts") or 1)))
                )
                if pending_sleep > 0.0:
                    if not self._sleep_interruptible(pending_sleep, stop_event=stop_event, sleeper=sleeper):
                        self.logger.emit("session_ended", reason="stop_requested", cycles=cycles)
                        return 0, {"status": "session_ended", "reason": "stop_requested", "cycles": cycles}
                continue
            if res_status == "active_battle_backoff":
                self._active_battle_backoff_streak += 1
                if self._active_battle_backoff_streak <= 1:
                    backoff_s = self.scheduler.clamp_delay_to_active_window(
                        max(1.0, float(getattr(self.config.combat, "battle_reconcile_backoff_s", 30.0)))
                    )
                    if backoff_s > 0.0:
                        if not self._sleep_interruptible(backoff_s, stop_event=stop_event, sleeper=sleeper):
                            self.logger.emit("session_ended", reason="stop_requested", cycles=cycles)
                            return 0, {"status": "session_ended", "reason": "stop_requested", "cycles": cycles}
                    continue
                self._active_battle_backoff_streak = 0
                brk = self.scheduler.end_session_with_break()
                self.logger.emit(
                    "session_ended",
                    reason="active_battle_backoff",
                    cycles=cycles,
                    break_until=brk["break_until"],
                    break_seconds=brk["break_seconds"],
                )
                return 0, {
                    "status": "session_ended",
                    "reason": "active_battle_backoff",
                    "cycles": cycles,
                    "break_until": brk["break_until"],
                    "break_seconds": brk["break_seconds"],
                }
            self._active_battle_backoff_streak = 0
            if res.get("status") == "idle":
                # V3.1: Use a shorter reasonable break (90-180s) for temporary idle_no_safe_action
                # instead of a full 5-15m session break, while respecting configured schedule bounds & rest window.
                max_sched_s = max(0.0, float(self.config.schedule.max_break_minutes) * 60.0)
                if max_sched_s <= 0.0:
                    idle_lo, idle_hi = 0.0, 0.0
                else:
                    min_sched_s = max(0.0, float(self.config.schedule.min_break_minutes) * 60.0)
                    cfg_idle_lo = max(30.0, float(getattr(self.config.schedule, "idle_min_break_seconds", 90.0)))
                    cfg_idle_hi = max(cfg_idle_lo, float(getattr(self.config.schedule, "idle_max_break_seconds", 180.0)))
                    idle_lo = min(cfg_idle_lo, min_sched_s) if min_sched_s > 0.0 else min(cfg_idle_lo, max_sched_s)
                    idle_hi = min(cfg_idle_hi, max_sched_s)
                    if idle_hi < idle_lo:
                        idle_hi = idle_lo
                brk = self.scheduler.end_session_with_break(min_break_s=idle_lo, max_break_s=idle_hi)
                self.logger.emit(
                    "session_ended",
                    reason=res.get("action") or "idle_no_safe_action",
                    cycles=cycles,
                    break_until=brk["break_until"],
                    break_seconds=brk["break_seconds"],
                )
                return 0, res
            if res.get("status") == "paused":
                self.logger.emit("session_ended", reason=res.get("reason") or "paused", cycles=cycles)
                return 0, {"status": "session_ended", "reason": res.get("reason") or "paused", "cycles": cycles}
            if res.get("status") == "recovery" and res.get("action") != "heal_fountain":
                brk = self.scheduler.end_session_with_break()
                self.logger.emit(
                    "session_ended",
                    reason=res.get("action") or "recovery",
                    cycles=cycles,
                    break_until=brk["break_until"],
                    break_seconds=brk["break_seconds"],
                )
                return 0, res
            if not self.scheduler.is_within_active_hours():
                continue
            inter_sleep = self.scheduler.clamp_delay_to_active_window(self.scheduler.sample_action_delay() * 2.0)
            if inter_sleep > 0.0:
                if not self._sleep_interruptible(inter_sleep, stop_event=stop_event, sleeper=sleeper):
                    self.logger.emit("session_ended", reason="stop_requested", cycles=cycles)
                    return 0, {"status": "session_ended", "reason": "stop_requested", "cycles": cycles}

    def run_day_loop(
        self,
        *,
        allow_idle_skip: bool = True,
        max_transient_errors: int = 3,
        max_sessions: Optional[int] = None,
        break_poll_chunk_s: float = 5.0,
        stop_event: Optional[threading.Event] = None,
        clock: Optional[Callable[[], float]] = None,
        sleeper: Optional[Callable[[float], None]] = None,
    ) -> tuple[int, dict[str, Any]]:
        """Continuously alternate human-paced sessions (20-40m) and breaks (5-15m) within the active window.

        Immediately begins the next session at `break_until` without waiting for a 30-min systemd timer tick.
        Exits cleanly with code 0 when reaching the rest boundary (02:10 VN) or when remaining active window
        after a break is too short for a new session (< min_session_minutes), clearing state/break cleanly.
        """
        get_now = clock or self.scheduler._now
        sessions_run = 0
        total_cycles = 0
        session_history: list[dict[str, Any]] = []

        self.logger.emit(
            "day_loop_started",
            active_window=self.scheduler.config.active_window_str(),
            rest_window=self.scheduler.config.rest_window_str(),
            timezone=self.scheduler.config.timezone,
            min_session_m=self.scheduler.config.min_session_minutes,
            max_session_m=self.scheduler.config.max_session_minutes,
            min_break_m=self.scheduler.config.min_break_minutes,
            max_break_m=self.scheduler.config.max_break_minutes,
        )

        while True:
            if stop_event is not None and stop_event.is_set():
                self.logger.emit(
                    "day_loop_ended",
                    reason="stop_requested",
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return 0, {
                    "status": "day_loop_ended",
                    "reason": "stop_requested",
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            now_ts = float(get_now())
            if not self.scheduler.is_within_active_hours(now_ts):
                self.scheduler.clear_for_rest(now_ts=now_ts)
                reason = self.scheduler.outside_active_hours_reason(now_ts)
                self.logger.emit(
                    "day_loop_ended",
                    reason=reason,
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return 0, {
                    "status": "day_loop_ended",
                    "reason": reason,
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            allowed, pre_reason = self.scheduler.can_play(now_ts=now_ts, mutate=False)
            if not allowed:
                if pre_reason.startswith("on_human_break") and self.scheduler.state.break_until > now_ts:
                    break_target = float(self.scheduler.state.break_until)
                    can_start_after, after_reason = self.scheduler.can_start_new_session_at(break_target)
                    if not can_start_after:
                        self.scheduler.clear_for_rest(now_ts=now_ts)
                        reason = f"no_session_after_break ({after_reason})"
                        self.logger.emit(
                            "day_loop_ended",
                            reason=reason,
                            sessions=sessions_run,
                            total_cycles=total_cycles,
                        )
                        return 0, {
                            "status": "day_loop_ended",
                            "reason": reason,
                            "sessions": sessions_run,
                            "total_cycles": total_cycles,
                            "history": session_history,
                        }
                    # Release idle world/browser handles during human break
                    try:
                        self.client.close()
                    except Exception:
                        pass
                    self.logger.emit(
                        "break_wait_started",
                        break_until=break_target,
                        break_seconds=max(0, int(round(break_target - now_ts))),
                        next_session_at=break_target,
                        sessions_completed=sessions_run,
                    )
                    woke, wake_reason = self.scheduler.wait_for_break(
                        break_target,
                        stop_event=stop_event,
                        clock=get_now,
                        sleeper=sleeper,
                        chunk_s=break_poll_chunk_s,
                    )
                    if not woke:
                        end_now = float(get_now())
                        if not self.scheduler.is_within_active_hours(end_now):
                            self.scheduler.clear_for_rest(now_ts=end_now)
                        self.logger.emit(
                            "day_loop_ended",
                            reason=wake_reason,
                            sessions=sessions_run,
                            total_cycles=total_cycles,
                        )
                        return 0, {
                            "status": "day_loop_ended",
                            "reason": wake_reason,
                            "sessions": sessions_run,
                            "total_cycles": total_cycles,
                            "history": session_history,
                        }
                    self.logger.emit(
                        "break_wait_finished",
                        break_until=break_target,
                        actual_at=float(get_now()),
                        sessions_completed=sessions_run,
                    )
                    continue

                if pre_reason.startswith("session_complete_entering_break"):
                    # Persist transition from expired session -> break_until, then wait in next iteration
                    self.scheduler.can_play(now_ts=now_ts, mutate=True)
                    continue

                # insufficient_active_window or outside_active_hours
                self.scheduler.clear_for_rest(now_ts=now_ts)
                self.logger.emit(
                    "day_loop_ended",
                    reason=pre_reason,
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return 0, {
                    "status": "day_loop_ended",
                    "reason": pre_reason,
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            # Start a fresh human-paced session
            self._reset_session_context()
            session_started_clock = float(get_now())
            rc, payload = self.run_session_loop(
                allow_idle_skip=allow_idle_skip,
                max_transient_errors=max_transient_errors,
                stop_event=stop_event,
                sleeper=sleeper,
            )
            sessions_run += 1
            sess_cycles = int(payload.get("cycles") or 0) if isinstance(payload, dict) else 0
            total_cycles += sess_cycles
            session_history.append({
                "session_index": sessions_run,
                "started_at": session_started_clock,
                "ended_at": float(get_now()),
                "rc": rc,
                "reason": payload.get("reason") if isinstance(payload, dict) else None,
                "cycles": sess_cycles,
                "break_until": self.scheduler.state.break_until,
            })

            try:
                self.client.close()
            except Exception:
                pass

            if rc != 0:
                self.logger.emit(
                    "day_loop_ended",
                    reason="session_nonzero_exit",
                    rc=rc,
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return rc, {
                    "status": "day_loop_ended",
                    "reason": "session_nonzero_exit",
                    "rc": rc,
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            if max_sessions is not None and sessions_run >= int(max_sessions):
                self.logger.emit(
                    "day_loop_ended",
                    reason="max_sessions_reached",
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return 0, {
                    "status": "day_loop_ended",
                    "reason": "max_sessions_reached",
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            if stop_event is not None and stop_event.is_set():
                self.logger.emit(
                    "day_loop_ended",
                    reason="stop_requested",
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return 0, {
                    "status": "day_loop_ended",
                    "reason": "stop_requested",
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            after_now = float(get_now())
            if not self.scheduler.is_within_active_hours(after_now):
                self.scheduler.clear_for_rest(now_ts=after_now)
                reason = self.scheduler.outside_active_hours_reason(after_now)
                self.logger.emit(
                    "day_loop_ended",
                    reason=reason,
                    sessions=sessions_run,
                    total_cycles=total_cycles,
                )
                return 0, {
                    "status": "day_loop_ended",
                    "reason": reason,
                    "sessions": sessions_run,
                    "total_cycles": total_cycles,
                    "history": session_history,
                }

            # Safety guard: prevent tight spin if session returned early without setting a break
            allowed_after, _ = self.scheduler.can_play(now_ts=after_now, mutate=False)
            if allowed_after:
                self.scheduler.end_session_with_break(now_ts=after_now)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="DawnGlass Phase-1 Gold Optimization Bot")
    parser.add_argument("--status", action="store_true", help="Print live public snapshot & bot status (read-only)")
    parser.add_argument("--check-auth", action="store_true", help="Check credentials/wallet SIWE auth readiness")
    parser.add_argument("--wallet-auth", action="store_true", help="Run live HTTP SIWE wallet authentication & verify session")
    parser.add_argument(
        "--wallet-register-browser",
        action="store_true",
        help="Launch headed Chrome on DISPLAY :78 with EIP-1193 SIWE provider to reach Turnstile registration screen",
    )
    parser.add_argument(
        "--wallet-register-watch",
        action="store_true",
        help="Attach to headed Chrome (CDP 9225) and watch until Turnstile + SIWE registration completes",
    )
    parser.add_argument("--watch", action="store_true", help="Keep watching after --wallet-register-browser reaches Turnstile")
    parser.add_argument("--watch-timeout", type=float, default=21600.0, help="Watcher timeout in seconds (default 6h)")
    parser.add_argument("--poll-interval", type=float, default=2.0, help="Watcher CDP poll interval in seconds")
    parser.add_argument("--no-restart-chrome", action="store_true", help="Reuse existing Chrome on CDP 9225 if running")
    parser.add_argument("--keep-chrome-open", action="store_true", help="Do not auto-close Chrome 9225 after registration completes")
    parser.add_argument("--dry-run", action="store_true", help="Evaluate schedule & strategy without mutating server")
    parser.add_argument("--once", action="store_true", help="Run a single human-paced cycle")
    parser.add_argument("--session", action="store_true", help="Run until randomized session duration finishes")
    parser.add_argument(
        "--day-loop",
        "--session-day",
        dest="day_loop",
        action="store_true",
        help="Run continuous session<->break loop within active window (07:10-02:10 VN) until rest",
    )
    parser.add_argument("--max-sessions", type=int, default=None, help="Optional max sessions cap for --day-loop")
    parser.add_argument("--break-poll-seconds", type=float, default=5.0, help="Break sleep check interval (default 5s)")
    parser.add_argument("--play-loop", action="store_true", help="Run bounded play loop (controlled by --max-battles/--max-cycles/--max-minutes)")
    parser.add_argument("--max-battles", type=int, default=3, help="Max battles for --play-loop (default 3)")
    parser.add_argument("--max-cycles", type=int, default=12, help="Max cycles for --play-loop (default 12)")
    parser.add_argument("--max-minutes", type=float, default=12.0, help="Max duration in minutes for --play-loop (default 12)")
    parser.add_argument("--no-idle-skip", action="store_true", help="Disable natural idle tick skip for deterministic testing")
    args = parser.parse_args(argv)

    cfg = BotConfig.from_env()
    bot = DawnGlassBot(cfg)

    if args.wallet_register_browser:
        flow = WalletRegisterBrowserFlow(cfg, bot.logger, bot.state)
        res = flow.run_register_browser(
            restart_chrome=not args.no_restart_chrome,
            watch=args.watch,
            poll_interval_s=args.poll_interval,
            timeout_s=args.watch_timeout,
            close_chrome_on_complete=not args.keep_chrome_open,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("status") in ("turnstile_ready", "wallet_registered", "skipped") else 1

    if args.wallet_register_watch:
        flow = WalletRegisterBrowserFlow(cfg, bot.logger, bot.state)
        res = flow.run_watcher_only(
            poll_interval_s=args.poll_interval,
            timeout_s=args.watch_timeout,
            close_chrome_on_complete=not args.keep_chrome_open,
        )
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0 if res.get("status") in ("wallet_registered", "skipped") else 1

    if args.status:
        pub = bot.client.public_health_snapshot()
        allowed, sched_reason = bot.scheduler.can_play(mutate=False)
        out = {
            "auth_mode": cfg.auth_mode,
            "wallet_address": bot.client.creds.wallet_address or cfg.expected_wallet_address,
            "account_email": bot.client.creds.email,
            "registration_status": bot.client.creds.registration_status,
            "ink_auth": pub.get("ink"),
            "turnstile_active": pub["turnstile_active"],
            "players_online": (pub.get("online") or {}).get("players"),
            "gold_exchange_phase1_blocked": not cfg.economy.allow_gold_exchange,
            "schedule_allowed": allowed,
            "schedule_reason": sched_reason,
            "state": bot.state.data,
        }
        print(json.dumps(out, indent=2, ensure_ascii=False))
        return 0

    if args.wallet_auth:
        try:
            res = bot.client.login_with_wallet()
            methods = bot.client.get_auth_methods()
            chars = bot.client.list_characters()
            bot.state.update(
                wallet_address=res.wallet_address,
                auth_mode="wallet",
                session_file=str(cfg.session_path),
                registration_status=bot.client.creds.registration_status,
                consecutive_errors=0,
                last_error=None,
                last_error_screenshot=None,
            )
            print(json.dumps({
                "status": "authenticated",
                "wallet_address": res.wallet_address,
                "chain_id": res.chain_id,
                "session_file": str(cfg.session_path),
                "methods": {
                    "address": methods.get("address"),
                    "has_username": bool(methods.get("username")),
                },
                "characters_count": len(chars),
            }, indent=2, ensure_ascii=False))
            return 0
        except WalletTurnstileRegistrationBlocker as blk:
            bot.logger.emit("blocked_turnstile_wallet", level="WARN", detail=str(blk))
            bot.state.update(
                wallet_address=cfg.expected_wallet_address,
                auth_mode="wallet",
                registration_status=bot.client.creds.registration_status,
                last_error=str(blk),
            )
            print(json.dumps({
                "status": "blocked",
                "blocker": "CLOUDFLARE_TURNSTILE_WALLET_REGISTER",
                "wallet_address": cfg.expected_wallet_address,
                "detail": str(blk),
            }, indent=2, ensure_ascii=False))
            return 2

    if args.check_auth:
        try:
            if cfg.auth_mode == "wallet":
                res = bot.client.login_with_wallet()
                print(json.dumps({"ready": True, "auth_mode": "wallet", "wallet_address": res.wallet_address}))
                return 0
            bot.client.ensure_registered()
            print(json.dumps({"ready": True, "auth_mode": "email", "email": bot.client.creds.email}))
            return 0
        except (TurnstileRegistrationBlocker, WalletTurnstileRegistrationBlocker) as blk:
            bot.logger.emit("blocked_turnstile", level="WARN", detail=str(blk))
            bot.state.update(
                account_email=bot.client.creds.email,
                wallet_address=cfg.expected_wallet_address,
                registration_status=bot.client.creds.registration_status,
                last_error=str(blk),
            )
            blocker_code = (
                "CLOUDFLARE_TURNSTILE_WALLET_REGISTER"
                if isinstance(blk, WalletTurnstileRegistrationBlocker)
                else "CLOUDFLARE_TURNSTILE_REGISTER"
            )
            print(json.dumps({"ready": False, "blocker": blocker_code, "detail": str(blk)}, indent=2))
            return 2

    if args.dry_run:
        allowed, reason = bot.scheduler.can_play(mutate=False)
        plans = {
            f"lv{lv}": bot.strategy.choose_hunting_spot(lv).__dict__
            for lv in (1, 4, 15, 25)
        }
        print(json.dumps({
            "dry_run": True,
            "registration_status": bot.client.creds.registration_status,
            "schedule_allowed": allowed,
            "schedule_reason": reason,
            "sample_plans": plans,
        }, indent=2))
        return 0

    lock = ProcessLock(cfg.state_dir / "bot.lock")
    if not lock.acquire():
        bot.logger.emit("lock_busy", level="INFO")
        print(json.dumps({"status": "skipped", "reason": "lock_held_by_another_instance"}))
        return 0

    stop_event = threading.Event()
    prev_sigterm = None
    prev_sigint = None
    if args.day_loop or args.session:
        def _handle_stop(signum, _frame):
            stop_event.set()
        try:
            prev_sigterm = signal.signal(signal.SIGTERM, _handle_stop)
            prev_sigint = signal.signal(signal.SIGINT, _handle_stop)
        except Exception:
            prev_sigterm = None
            prev_sigint = None

    try:
        if args.play_loop:
            started_ts = time.monotonic()
            deadline_ts = started_ts + max(0.5, args.max_minutes) * 60.0
            cycles = 0
            battles = 0
            history: list[dict[str, Any]] = []
            while cycles < args.max_cycles and battles < args.max_battles and time.monotonic() < deadline_ts:
                res = bot.run_single_cycle(allow_idle_skip=not args.no_idle_skip)
                cycles += 1
                history.append(res)
                outcome = res.get("outcome") if isinstance(res, dict) else {}
                if isinstance(outcome, dict) and outcome.get("battle_fought"):
                    battles += 1
                if res.get("status") in ("paused", "idle"):
                    break
                if res.get("status") == "recovery" and res.get("action") == "rest_energy":
                    break
                if not bot.scheduler.is_within_active_hours():
                    break
                loop_sleep = bot.scheduler.clamp_delay_to_active_window(bot.scheduler.sample_action_delay() * 1.2)
                if loop_sleep > 0.0:
                    time.sleep(loop_sleep)
            print(json.dumps({
                "status": "play_loop_finished",
                "cycles": cycles,
                "battles": battles,
                "elapsed_s": round(time.monotonic() - started_ts, 2),
                "history": history,
            }, indent=2, ensure_ascii=False))
            return 0
        if args.day_loop:
            rc, payload = bot.run_day_loop(
                allow_idle_skip=not args.no_idle_skip,
                max_sessions=args.max_sessions,
                break_poll_chunk_s=args.break_poll_seconds,
                stop_event=stop_event,
            )
            print(json.dumps(payload, ensure_ascii=False))
            return rc
        if args.session:
            rc, payload = bot.run_session_loop(
                allow_idle_skip=not args.no_idle_skip,
                stop_event=stop_event,
            )
            print(json.dumps(payload))
            return rc
        else:
            res = bot.run_single_cycle(allow_idle_skip=not args.no_idle_skip)
            print(json.dumps(res, indent=2))
            return 0
    except (TurnstileRegistrationBlocker, WalletTurnstileRegistrationBlocker) as blk:
        bot.logger.emit("blocked_turnstile", level="WARN", detail=str(blk))
        bot.state.update(
            account_email=bot.client.creds.email,
            wallet_address=cfg.expected_wallet_address,
            registration_status=bot.client.creds.registration_status,
            last_error=str(blk),
        )
        blocker_code = (
            "CLOUDFLARE_TURNSTILE_WALLET_REGISTER"
            if isinstance(blk, WalletTurnstileRegistrationBlocker)
            else "CLOUDFLARE_TURNSTILE_REGISTER"
        )
        print(json.dumps({"status": "blocked", "blocker": blocker_code, "detail": str(blk)}, indent=2))
        return 2
    except Exception as exc:
        shot = bot.client.capture_error_screenshot("error")
        bot.logger.emit("cycle_error", level="ERROR", error=str(exc), screenshot=str(shot) if shot else None)
        bot.state.update(
            consecutive_errors=int(bot.state.data.get("consecutive_errors", 0)) + 1,
            last_error=str(exc),
            last_error_screenshot=str(shot) if shot else None,
        )
        bot._save_active_char_state()
        print(json.dumps({"status": "error", "error": str(exc), "screenshot": str(shot) if shot else None}, indent=2))
        return 1
    finally:
        if prev_sigterm is not None:
            try:
                signal.signal(signal.SIGTERM, prev_sigterm)
            except Exception:
                pass
        if prev_sigint is not None:
            try:
                signal.signal(signal.SIGINT, prev_sigint)
            except Exception:
                pass
        bot.client.close()
        lock.release()


if __name__ == "__main__":
    sys.exit(main())
