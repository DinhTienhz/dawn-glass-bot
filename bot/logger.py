"""Structured JSONL logger (with secret redaction & rotation) and persistent resumable bot state."""
from __future__ import annotations

import datetime
import json
import os
import re
from pathlib import Path
from typing import Any

REDACTED_KEYS = frozenset({
    "password",
    "accesstoken",
    "access_token",
    "token",
    "sessiontoken",
    "session_token",
    "cookie",
    "authorization",
    "bearer",
    "privatekey",
    "private_key",
    "privkey",
    "signature",
    "sig",
    "seed",
    "mnemonic",
    "humantoken",
})

# Redact accidentally embedded secrets inside error strings / text values
_SECRET_VALUE_PATTERNS = (
    (re.compile(r"(Bearer\s+)[A-Za-z0-9._\-+/=]+", re.I), r"\1***REDACTED***"),
    (re.compile(r"\beyJ[A-Za-z0-9_\-]{10,}\.[A-Za-z0-9_\-]{10,}\.[A-Za-z0-9_\-]{10,}\b"), "***REDACTED_JWT***"),
    (re.compile(r"\b0x[0-9a-fA-F]{130}\b"), "***REDACTED_SIG***"),
    (re.compile(r"\b0x[0-9a-fA-F]{64}\b"), "***REDACTED_HEX64***"),
)


def _sanitize_str(text: str) -> str:
    out = text
    for pat, repl in _SECRET_VALUE_PATTERNS:
        out = pat.sub(repl, out)
    return out


def _sanitize(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {
            k: ("***REDACTED***" if k.lower() in REDACTED_KEYS else _sanitize(v))
            for k, v in obj.items()
        }
    if isinstance(obj, list):
        return [_sanitize(v) for v in obj]
    if isinstance(obj, str):
        return _sanitize_str(obj)
    return obj


class EventLogger:
    """Append-only JSONL logger with automatic size rotation and secret redaction."""

    def __init__(
        self,
        log_path: Path,
        *,
        max_bytes: int = 5 * 1024 * 1024,
        backup_count: int = 3,
    ):
        self.log_path = log_path
        self.max_bytes = max(1024, int(max_bytes))
        self.backup_count = max(1, int(backup_count))
        self.log_path.parent.mkdir(parents=True, exist_ok=True)

    def _rotate_if_needed(self) -> None:
        try:
            if not self.log_path.exists() or self.log_path.stat().st_size < self.max_bytes:
                return
            for idx in range(self.backup_count - 1, 0, -1):
                src = Path(f"{self.log_path}.{idx}")
                dst = Path(f"{self.log_path}.{idx + 1}")
                if src.exists():
                    src.replace(dst)
            self.log_path.replace(Path(f"{self.log_path}.1"))
        except OSError:
            pass

    def emit(self, event: str, level: str = "INFO", **fields: Any) -> dict[str, Any]:
        if not isinstance(level, str):
            fields.setdefault("char_level", level)
            level = "INFO"
        record = {
            "ts": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "level": level,
            "event": event,
            **_sanitize(fields),
        }
        self._rotate_if_needed()
        with open(self.log_path, "a", encoding="utf-8") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")
        return record


def normalize_stale_error_fields(
    data: dict[str, Any],
    *,
    now_iso: str | None = None,
) -> bool:
    """Clear stale `last_error` / `last_error_screenshot` when `consecutive_errors <= 0`.

    Returns True if `data` was modified, False otherwise.
    Backward-compatible with legacy/minimal state dicts that omit error keys.
    """
    if not isinstance(data, dict):
        return False
    if "consecutive_errors" not in data and "last_error" not in data:
        return False
    try:
        consec_err = int(data.get("consecutive_errors") or 0)
    except (TypeError, ValueError):
        consec_err = 0
    if consec_err > 0:
        return False

    raw_err = data.get("last_error")
    raw_shot = data.get("last_error_screenshot")
    has_stale_err = (isinstance(raw_err, str) and bool(raw_err.strip())) or (
        raw_err is not None and not isinstance(raw_err, str)
    )
    has_stale_shot = (isinstance(raw_shot, str) and bool(raw_shot.strip())) or (
        raw_shot is not None and not isinstance(raw_shot, str)
    )
    has_empty_str = (raw_err == "") or (raw_shot == "")

    if not (has_stale_err or has_stale_shot or has_empty_str):
        return False

    ts_iso = now_iso or datetime.datetime.now(datetime.timezone.utc).isoformat()
    data["consecutive_errors"] = 0
    data["last_error"] = None
    data["last_error_screenshot"] = None
    data["last_error_at"] = None
    if has_stale_err or has_stale_shot:
        data["last_error_cleared_at"] = ts_iso
    return True


class StateStore:
    """Atomic JSON state persistence for clean resume across sessions and errors."""

    def __init__(self, state_path: Path, defaults: dict[str, Any] | None = None):
        self.state_path = state_path
        self._custom_defaults = dict(defaults) if defaults is not None else None
        self._loaded_from_disk = False
        self.state_path.parent.mkdir(parents=True, exist_ok=True)
        self.data: dict[str, Any] = self._load()
        if self._loaded_from_disk:
            self.normalize_stale_error(persist=True)

    @staticmethod
    def _defaults() -> dict[str, Any]:
        return {
            "account_email": None,
            "registration_status": "unknown",
            "active_character_id": None,
            "active_character_name": None,
            "last_map_id": None,
            "last_level": None,
            "last_gold": None,
            "last_bank_gold": None,
            "last_energy": None,
            "battles_won": 0,
            "battles_lost": 0,
            "quests_completed": 0,
            "crafts_completed": 0,
            "gather_nodes_harvested": 0,
            "achievements_claimed": 0,
            "last_opportunistic_gather_at": 0,
            "profession_levels": {},
            "items_dismantled": 0,
            "total_dust_dismantled": 0,
            "smithy_mode": "outdoor",
            "last_town_trip_at": 0,
            "smithy_cooldown_until": 0,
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
            "consecutive_errors": 0,
            "last_error": None,
            "last_error_at": None,
            "last_error_cleared_at": None,
            "last_error_screenshot": None,
            "updated_at": None,
        }

    def _initial_defaults(self) -> dict[str, Any]:
        if self._custom_defaults is not None:
            return dict(self._custom_defaults)
        return self._defaults()

    def _load(self) -> dict[str, Any]:
        if self.state_path.exists():
            try:
                raw = json.loads(self.state_path.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    merged = self._initial_defaults()
                    merged.update(raw)
                    self._loaded_from_disk = True
                    return merged
            except Exception:
                # Preserve corrupt state file for forensics and recover cleanly
                try:
                    corrupt_path = self.state_path.with_suffix(".corrupt.json")
                    self.state_path.replace(corrupt_path)
                except OSError:
                    pass
        return self._initial_defaults()

    def _write(self) -> None:
        tmp = self.state_path.parent / f".{self.state_path.name}.{os.getpid()}.tmp"
        payload = json.dumps(self.data, indent=2, ensure_ascii=False) + "\n"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(payload)
            f.flush()
            try:
                os.fsync(f.fileno())
            except OSError:
                pass
        os.replace(tmp, self.state_path)

    def normalize_stale_error(
        self,
        *,
        persist: bool = True,
        now_iso: str | None = None,
    ) -> bool:
        """Clear stale `last_error` when `consecutive_errors <= 0` and optionally persist atomically."""
        ts_iso = now_iso or datetime.datetime.now(datetime.timezone.utc).isoformat()
        changed = normalize_stale_error_fields(self.data, now_iso=ts_iso)
        if changed and persist:
            if not self.data.get("updated_at"):
                self.data["updated_at"] = ts_iso
            self._write()
        return changed

    def update(self, **kwargs: Any) -> None:
        now_iso = datetime.datetime.now(datetime.timezone.utc).isoformat()
        sanitized = _sanitize(kwargs)
        try:
            prev_consec = int(self.data.get("consecutive_errors") or 0)
        except (TypeError, ValueError):
            prev_consec = 0
        had_error = (
            bool(self.data.get("last_error"))
            or bool(self.data.get("last_error_screenshot"))
            or prev_consec > 0
        )

        if "last_error" in sanitized:
            new_err = sanitized["last_error"]
            if isinstance(new_err, str) and not new_err.strip():
                sanitized["last_error"] = None
                new_err = None
            if new_err is not None:
                sanitized.setdefault("last_error_at", now_iso)
                sanitized.setdefault("last_error_cleared_at", None)
                sanitized.setdefault("last_error_screenshot", None)
            else:
                sanitized.setdefault("last_error_screenshot", None)
                sanitized.setdefault("last_error_at", None)
                if had_error:
                    sanitized.setdefault("last_error_cleared_at", now_iso)
        elif "consecutive_errors" in sanitized:
            try:
                new_consec = int(sanitized["consecutive_errors"] or 0)
            except (TypeError, ValueError):
                new_consec = 0
            if new_consec <= 0:
                sanitized["consecutive_errors"] = 0
                sanitized.setdefault("last_error", None)
                sanitized.setdefault("last_error_screenshot", None)
                sanitized.setdefault("last_error_at", None)
                if had_error:
                    sanitized.setdefault("last_error_cleared_at", now_iso)

        self.data.update(sanitized)
        self.data["updated_at"] = now_iso
        self._write()
