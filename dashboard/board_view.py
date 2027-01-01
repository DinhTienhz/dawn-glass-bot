"""DawnGlass live-status tab (thay 'Bảng 2D') — read-only, poll 5s.

Dữ liệu: state/log của bot DawnGlass + systemd user timer. Không gọi API game,
không gửi lệnh điều khiển, không đọc hay hiển thị dữ liệu nhạy cảm.
"""
from __future__ import annotations

import collections
import json
import math
import os
import pathlib
import re
import subprocess
import threading
import time
from datetime import datetime, timedelta, timezone

HOME = pathlib.Path.home()
BOT_ROOT = pathlib.Path(os.environ.get(
    "DAWNGLASS_BOT_ROOT",
    str(pathlib.Path(__file__).resolve().parent.parent / "bot"),
)).resolve()
STATE = pathlib.Path(os.environ.get("DAWNGLASS_STATE_DIR", str(BOT_ROOT / "state")))
LOGS_DIR = pathlib.Path(os.environ.get("DAWNGLASS_LOGS_DIR", str(BOT_ROOT / "logs")))
LOGS = pathlib.Path(os.environ.get("DAWNGLASS_LOGS_FILE", str(LOGS_DIR / "bot_events.jsonl")))
GOLD_EXCHANGE_STATE = pathlib.Path(os.environ.get(
    "DAWNGLASS_GOLD_EXCHANGE_STATE",
    str(HOME / ".hermes" / "state" / "dawn_gold_exchange.json"),
))
VN = timezone(timedelta(hours=7))
ACTIVE_START_VN = (7, 10)
ACTIVE_END_VN = (2, 10)
ACTIVE_WINDOW_LABEL = "07:10–02:10"
REST_WINDOW_LABEL = "02:10–07:10"

_MAX_LOG_READ_BYTES = 50 * 1024 * 1024  # 50 MB safety cap
_LOG_LOCK = threading.Lock()
_LOG_CACHE: dict = {"sig": None, "items": [], "levels": {}, "event_types": [], "class_by_char": {}, "attrs_by_char": {}}

_RE_EMAIL = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
_RE_WALLET = re.compile(r"\b0x[a-fA-F0-9]{40}\b")
_RE_HOME_PATH = re.compile(r"/home/[A-Za-z0-9._-]+/[^\s\"'`,;})\]]+")
_RE_SENSITIVE_KEY = re.compile(
    r"(email|wallet_address|linked_address|session_file|session_path|profile_dir|"
    r"screenshot|token|cookie|authorization|api_key|auth_header|bearer|mnemonic)",
    re.IGNORECASE,
)

_QUEST_EVENT_SET = {
    "quest_accepted",
    "quest_claimed",
    "quest_resource_harvested",
    "quest_crafted",
    "quest_entity_interacted",
    "quest_visited_map",
}

_HEALTHY_PROGRESS_EVENTS = frozenset({
    "cycle_plan",
    "battle_completed",
    "quest_claimed",
    "quest_accepted",
    "quest_crafted",
    "quest_resource_harvested",
    "quest_entity_interacted",
    "quest_visited_map",
    "map_traveled",
    "fountain_heal_finished",
    "town_hub_routine",
    "attributes_updated",
    "spell_upgraded",
    "day_loop_ended",
})


def classify_last_error(
    consec_err: int,
    last_error: str | None,
    *,
    last_error_at=None,
    last_error_cleared_at=None,
    service_info: dict | None = None,
    last_error_event: dict | None = None,
    bot_updated_at=None,
    last_ok_event_ts=None,
) -> dict:
    """Classify bot `last_error` as active vs stale vs none to prevent false red alerts.

    - Active only when `consecutive_errors > 0`, or bot systemd service failed,
      or the latest ERROR log event has not been superseded by healthy progress/recovery.
    - Stale when `last_error` text still exists in state while `consecutive_errors == 0`
      and neither service nor recent cycle is actively failing.
    """
    try:
        err_cnt = max(0, int(consec_err or 0))
    except (TypeError, ValueError):
        err_cnt = 0

    err_text = _redact_text(str(last_error or "")).strip()
    err_at_ts = _iso_ts(last_error_at)
    cleared_at_ts = _iso_ts(last_error_cleared_at)
    updated_ts = _iso_ts(bot_updated_at)
    ok_ts = _iso_ts(last_ok_event_ts)

    svc = service_info if isinstance(service_info, dict) else {}
    svc_active = str(svc.get("ActiveState") or "").strip().lower()
    svc_result = str(svc.get("Result") or "").strip().lower()
    svc_exit = str(svc.get("ExecMainStatus") if svc.get("ExecMainStatus") is not None else "").strip()
    service_failed = (
        svc_active == "failed"
        or (svc_active not in ("", "active", "activating") and svc_result not in ("", "success"))
        or (svc_active not in ("", "active", "activating") and svc_exit not in ("", "0"))
    )

    err_ev_ts = _iso_ts((last_error_event or {}).get("ts")) if isinstance(last_error_event, dict) else None
    recent_error_resolved = False
    recent_cycle_failed = False
    if err_ev_ts is not None:
        if err_cnt == 0 and not service_failed:
            if (
                (ok_ts is not None and ok_ts > err_ev_ts)
                or (cleared_at_ts is not None and cleared_at_ts >= err_ev_ts)
                or (updated_ts is not None and updated_ts > err_ev_ts + 5.0)
            ):
                recent_error_resolved = True
            else:
                recent_cycle_failed = True
        else:
            recent_cycle_failed = True

    if err_at_ts is None and err_text and isinstance(last_error_event, dict) and err_ev_ts is not None:
        ev_detail = str(last_error_event.get("detail") or "")
        if ev_detail and (err_text in ev_detail or ev_detail in err_text):
            err_at_ts = err_ev_ts

    if not err_text:
        is_active = False
        is_stale = False
        status = "none"
    else:
        is_active = bool(err_cnt > 0 or service_failed or recent_cycle_failed)
        is_stale = not is_active
        status = "active" if is_active else "stale"

    return {
        "last_error": err_text or None,
        "last_error_active": is_active,
        "last_error_stale": is_stale,
        "last_error_status": status,
        "last_error_at": err_at_ts,
        "last_error_cleared_at": cleared_at_ts,
        "service_failed": service_failed,
        "recent_cycle_failed": recent_cycle_failed,
        "recent_error_resolved": recent_error_resolved,
    }


def _short_id(val, n: int = 8) -> str:
    if not val:
        return ""
    s = str(val)
    return s[:n] if len(s) > n else s


def _mask_wallet(addr: str) -> str:
    if len(addr) >= 12 and addr.startswith("0x"):
        return f"{addr[:6]}…{addr[-4:]}"
    return "[redacted]"


def _redact_text(val: str) -> str:
    if not val:
        return val
    s = _RE_EMAIL.sub("[redacted-email]", val)
    s = _RE_WALLET.sub(lambda m: _mask_wallet(m.group(0)), s)

    def _path_sub(m: re.Match) -> str:
        p = m.group(0)
        base = p.rsplit("/", 1)[-1]
        if "dawnglass-session" in base or ".json" in base and "session" in p.lower():
            return "[redacted-session-path]"
        return f"<path>/{base}" if base else "<path>"

    s = _RE_HOME_PATH.sub(_path_sub, s)
    return s


def _sanitize_value(key: str, val):
    k = str(key or "")
    if _RE_SENSITIVE_KEY.search(k):
        kl = k.lower()
        if "wallet" in kl or "linked_address" in kl:
            if isinstance(val, str) and _RE_WALLET.fullmatch(val.strip()):
                return _mask_wallet(val.strip())
            return "[redacted]"
        return "[redacted]"
    if isinstance(val, str):
        return _redact_text(val)
    if isinstance(val, dict):
        return {str(dk): _sanitize_value(str(dk), dv) for dk, dv in val.items()}
    if isinstance(val, list):
        return [_sanitize_value(k, item) for item in val]
    return val


def _sanitize_event(ev: dict) -> dict:
    out = {}
    for k, v in ev.items():
        ks = str(k)
        if ks.lower() in ("account_email", "session_file", "session_path"):
            out[ks] = "[redacted]"
            continue
        out[ks] = _sanitize_value(ks, v)
    return out


def _normalize_level(raw_level) -> str:
    s = str(raw_level or "INFO").strip().upper()
    if s in ("INFO", "WARN", "ERROR", "DEBUG"):
        return s
    if s == "WARNING":
        return "WARN"
    if s in ("CRITICAL", "FATAL"):
        return "ERROR"
    # Early cycle_plan events used `level` for char_level (1..4)
    return "INFO"


def _load(path: pathlib.Path, default=None):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return {} if default is None else default


def _file_mtime(path: pathlib.Path):
    try:
        return path.stat().st_mtime
    except Exception:
        return None


def _iso_ts(s):
    """ISO UTC or numeric epoch -> epoch seconds, None if unparseable."""
    if s is None or s == "":
        return None
    if isinstance(s, (int, float)):
        return float(s) if s > 0 else None
    try:
        return datetime.fromisoformat(str(s).replace("Z", "+00:00")).timestamp()
    except Exception:
        return None


def _parse_sys_time(s):
    s = (s or "").strip()
    if not s or s == "-":
        return None
    m = re.search(
        r"(\d{4})-(\d{2})-(\d{2})[ T](\d{2}):(\d{2}):(\d{2})(?: ([+-]\d{2}):?(\d{2})?)?",
        s,
    )
    if not m:
        return None
    try:
        y, mo, d, hh, mm, ss = (int(m.group(i)) for i in range(1, 7))
        tzs = m.group(7)
        if tzs:
            sign = 1 if tzs[0] == "+" else -1
            tzh = int(tzs[1:3])
            tzm = int(m.group(8) or 0)
            take = timezone(sign * timedelta(hours=tzh, minutes=tzm))
        else:
            take = VN
        return datetime(y, mo, d, hh, mm, ss, tzinfo=take).timestamp()
    except Exception:
        return None


def _safe_pos_float(val):
    try:
        f = float(val)
    except Exception:
        return None
    if not math.isfinite(f) or f <= 0:
        return None
    return f


def _is_in_active_window_vn(
    ts: float,
    active_start: tuple[int, int] = ACTIVE_START_VN,
    active_end: tuple[int, int] = ACTIVE_END_VN,
) -> bool:
    dt = datetime.fromtimestamp(float(ts), tz=VN)
    cur_m = dt.hour * 60 + dt.minute
    start_m = int(active_start[0]) * 60 + int(active_start[1])
    end_m = int(active_end[0]) * 60 + int(active_end[1])
    if start_m == end_m:
        return False
    if start_m < end_m:
        return start_m <= cur_m < end_m
    return cur_m >= start_m or cur_m < end_m


def _bot_lock_process_alive(lock_path: pathlib.Path | None = None) -> tuple[bool, int | None]:
    """Read-only check whether the PID recorded in bot.lock is an alive DawnGlass bot process."""
    lp = lock_path or (STATE / "bot.lock")
    try:
        raw = lp.read_text(encoding="utf-8", errors="ignore").strip()
        if not raw:
            return False, None
        pid = int(raw.splitlines()[0].strip())
        if pid <= 1:
            return False, None
        proc = pathlib.Path(f"/proc/{pid}")
        if not proc.exists():
            return False, None
        status_txt = (proc / "status").read_text(encoding="utf-8", errors="ignore")
        for line in status_txt.splitlines():
            if line.startswith("State:") and ("Z" in line or "X" in line):
                return False, None
        cmdline = (proc / "cmdline").read_bytes().replace(b"\x00", b" ").decode("utf-8", "ignore")
        if "bot.bot" in cmdline or "run_bot.sh" in cmdline or "dawn-glass" in cmdline:
            return True, pid
    except Exception:
        pass
    return False, None


def compute_timer_phase(
    now: float,
    sysd: dict,
    sch: dict,
    *,
    bot_pid_alive: bool = False,
    active_start: tuple[int, int] = ACTIVE_START_VN,
    active_end: tuple[int, int] = ACTIVE_END_VN,
) -> dict:
    """Compute synchronized live phase & true next-session timestamp for Timer & Session card.

    Phases:
      - 'break':   bot service/process is active and waiting on scheduler break_until -> next_session_at == break_until
      - 'session': bot service/process is actively running a session -> next_session_at is None (expected_end_at shown)
      - 'rest':    outside 07:10-02:10 VN active window and bot stopped -> rest 02:10-07:10 (+ timer next tick)
      - 'idle':    inside active window but service/process inactive -> waiting on systemd watchdog timer tick
    """
    sv = (sysd or {}).get("service") or {}
    sv_state = str(sv.get("ActiveState") or "")
    sv_running = sv_state in ("active", "activating")
    bot_running = bool(sv_running or bot_pid_alive)

    in_window = _is_in_active_window_vn(now, active_start=active_start, active_end=active_end)
    sess_start = _safe_pos_float((sch or {}).get("session_started_at"))
    sess_dur = _safe_pos_float((sch or {}).get("session_target_duration_s"))
    expected_end_at = (sess_start + sess_dur) if (sess_start and sess_dur) else None
    break_until = _safe_pos_float((sch or {}).get("break_until"))
    break_active = bool(break_until is not None and break_until > now)
    session_active = bool(expected_end_at is not None and expected_end_at > now)
    timer_next = _safe_pos_float((sysd or {}).get("next_run"))

    if not in_window and not bot_running:
        phase = "rest"
        next_session_at = timer_next
        source = "rest_window"
        label = f"nghỉ {REST_WINDOW_LABEL}"
    elif not in_window and bot_running:
        phase = "session"
        next_session_at = None
        source = "active_session_closing"
        label = f"đang kết thúc session (nghỉ {REST_WINDOW_LABEL})"
    elif bot_running and break_active and not session_active:
        phase = "break"
        next_session_at = break_until
        source = "break_until"
        label = "phiên kế sau break"
    elif bot_running:
        phase = "session"
        next_session_at = None
        source = "active_session"
        label = "đang chạy session"
    else:
        phase = "idle"
        next_session_at = timer_next
        source = "systemd_timer"
        label = "chờ timer watchdog"

    return {
        "phase": phase,
        "in_active_window": in_window,
        "bot_process_alive": bot_running,
        "next_session_at": next_session_at,
        "next_session_source": source,
        "next_session_label": label,
        "expected_session_end_at": expected_end_at,
        "active_window": ACTIVE_WINDOW_LABEL,
        "rest_window": REST_WINDOW_LABEL,
    }


def _systemd_info():
    info = {"timer": {}, "service": {}, "next_run": None, "last_trigger": None}
    try:
        r = subprocess.run(
            [
                "systemctl", "--user", "show",
                "dawnglass-bot.timer", "dawnglass-bot.service",
                "-p", "Id", "-p", "ActiveState", "-p", "SubState", "-p", "Result",
                "-p", "ExecMainStatus", "-p", "LastTriggerUSec",
            ],
            capture_output=True, text=True, timeout=3,
        )
        cur = {}
        for line in r.stdout.splitlines():
            if "=" not in line:
                if cur:
                    if cur.get("Id") == "dawnglass-bot.timer":
                        info["timer"] = cur
                    elif cur.get("Id") == "dawnglass-bot.service":
                        info["service"] = cur
                cur = {}
                continue
            k, v = line.split("=", 1)
            cur[k] = v
        if cur:
            if cur.get("Id") == "dawnglass-bot.timer":
                info["timer"] = cur
            elif cur.get("Id") == "dawnglass-bot.service":
                info["service"] = cur
        info["last_trigger"] = _parse_sys_time(info["timer"].get("LastTriggerUSec"))
    except Exception:
        pass
    try:
        r = subprocess.run(
            ["systemctl", "--user", "list-timers", "dawnglass-bot.timer", "--no-pager"],
            capture_output=True, text=True, timeout=3,
        )
        for line in r.stdout.splitlines():
            if "dawnglass-bot.timer" in line:
                stamps = re.findall(
                    r"(?:[A-Z][a-z]{2}\s+)?\d{4}-\d{2}-\d{2}\s+\d{2}:\d{2}:\d{2}(?:\s+[+-]\d{2}(?::?\d{2})?)?",
                    line,
                )
                if len(stamps) >= 2:
                    info["next_run"] = _parse_sys_time(stamps[0])
                    if info["last_trigger"] is None:
                        info["last_trigger"] = _parse_sys_time(stamps[1])
                elif len(stamps) == 1:
                    # NEXTr column is "-" (timer's service is currently running) -> the lone stamp is LAST
                    if info["last_trigger"] is None:
                        info["last_trigger"] = _parse_sys_time(stamps[0])
                break
    except Exception:
        pass
    return info


def _parse_error_text(err) -> str:
    if err is None or err == "":
        return ""
    if isinstance(err, dict):
        code = err.get("code")
        msg = err.get("message") or err.get("detail")
        if code and msg:
            return f"{code}: {msg}"
        return json.dumps(err, ensure_ascii=False)
    s = str(err)
    # Extract nested JSON error if HTTP error wraps JSON
    idx = s.find("{")
    if idx != -1:
        prefix = s[:idx].strip().rstrip(":")
        try:
            obj = json.loads(s[idx:])
            if isinstance(obj, dict) and isinstance(obj.get("error"), dict):
                eobj = obj["error"]
                code = eobj.get("code") or ""
                msg = eobj.get("message") or ""
                extra = f"{code}: {msg}".strip(": ")
                if extra:
                    return f"{prefix} → {extra}" if prefix else extra
        except Exception:
            pass
    return s


def _detail(ev: dict) -> str:
    """Rich human-readable detail from sanitized event fields."""
    e = str(ev.get("event") or "")
    g = ev.get
    parts: list[str] = []

    if e == "battle_cmd":
        if g("cmd_type"):
            parts.append(str(g("cmd_type")))
        if g("phase"):
            parts.append(f"phase={g('phase')}")
    elif e == "cycle_plan":
        if g("plan_kind"):
            parts.append(str(g("plan_kind")))
        if g("quest_id"):
            parts.append(f"quest={g('quest_id')}")
        elif g("next_quest"):
            parts.append(f"next_quest={g('next_quest')}")
        if g("monster_id"):
            parts.append(f"monster={g('monster_id')}")
        elif g("hunt_monster"):
            parts.append(f"hunt={g('hunt_monster')}")
        m1, m2 = g("map_id"), g("target_map") or g("hunt_map")
        if m1 and m2 and m1 != m2:
            parts.append(f"{m1}→{m2}")
        elif m2 or m1:
            parts.append(f"@{m2 or m1}")
        lv = g("char_level")
        if lv is None and isinstance(g("level"), int):
            lv = g("level")
        if lv is not None:
            parts.append(f"Lv{lv}")
        if g("reason"):
            parts.append(str(g("reason")))
    elif e == "battle_completed":
        w = g("winner")
        parts.append("THẮNG" if w == "player" else ("THUA" if w == "enemy" else str(w or "?")))
        if g("turns") is not None:
            parts.append(f"{g('turns')} lượt")
    elif e == "battle_started":
        parts.append(f"{g('encounter_type') or '?'} ×{g('group_size') or '?'}")
        if g("encounter_id"):
            parts.append(str(g("encounter_id")))
    elif e == "resuming_active_battle":
        if g("phase"):
            parts.append(f"phase={g('phase')}")
    elif e == "battle_cmd_rejected":
        cmd = g("cmd")
        if isinstance(cmd, dict):
            ctype = cmd.get("type")
            uid = cmd.get("unitId")
            if ctype:
                parts.append(f"cmd={ctype}")
            if uid:
                parts.append(f"unit={str(uid)[:22]}")
        elif cmd:
            parts.append(f"cmd={cmd}")
        err_s = _parse_error_text(g("error"))
        if err_s:
            parts.append(err_s)
    elif e == "map_traveled":
        parts.append(f"{g('from_map') or g('from') or '?'} → {g('to_map') or g('to') or '?'}")
        if g("exit_id"):
            parts.append(f"exit={g('exit_id')}")
        if g("hops_done") is not None:
            parts.append(f"hops={g('hops_done')}")
    elif e == "no_safe_encounter_available":
        parts.append(f"target={g('target_monster') or '?'} @{g('map_id') or '?'}")
    elif e == "encounter_skipped_blacklisted":
        parts.append(f"{g('encounter_id') or '?'} @{g('map_id') or '?'}")
        if g("group_size") is not None:
            parts.append(f"×{g('group_size')}")
        if g("target_monster"):
            parts.append(f"target={g('target_monster')}")
    elif e == "encounter_lost_blacklisted":
        parts.append(f"{g('encounter_id') or '?'} @{g('map_id') or '?'}")
        if g("group_size") is not None:
            parts.append(f"×{g('group_size')}")
        if g("cooldown_s") is not None:
            parts.append(f"cooldown={int(g('cooldown_s')) // 60}m")
    elif e == "encounter_drifted_before_start":
        parts.append(f"{g('encounter_id') or '?'} dist={g('distance')}")
        cp, tp = g("char_pos"), g("target_pos")
        if isinstance(cp, dict) and isinstance(tp, dict):
            parts.append(f"({cp.get('x')},{cp.get('y')})→({tp.get('x')},{tp.get('y')})")
    elif e == "quest_claimed":
        parts.append(str(g("quest_id") or ""))
        if g("gold") is not None:
            parts.append(f"+{g('gold')}g")
        if g("xp") is not None:
            parts.append(f"+{g('xp')}xp")
    elif e == "quest_accepted":
        parts.append(str(g("quest_id") or ""))
    elif e == "quest_resource_harvested":
        parts.append(f"quest={g('quest_id') or '?'} · res={g('resource_id') or '?'}")
        if g("entity_id"):
            parts.append(str(g("entity_id")))
    elif e == "quest_crafted":
        parts.append(f"quest={g('quest_id') or '?'} · {g('recipe_id') or '?'} → {g('result') or '?'}")
        if g("map_id"):
            parts.append(f"@{g('map_id')}")
    elif e == "quest_visited_map":
        parts.append(f"quest={g('quest_id') or '?'} @{g('map_id') or '?'}")
    elif e == "quest_entity_interacted":
        parts.append(f"quest={g('quest_id') or '?'} · {g('kind') or '?'} ({g('entity_id') or '?'})")
    elif e in ("fountain_heal_started", "fountain_heal_finished"):
        parts.append(f"HP {g('hp')}/{g('max_hp')}")
        if g("restoring") is not None:
            parts.append(f"restoring={g('restoring')}")
    elif e == "session_resumed":
        if g("auth_method"):
            parts.append(f"auth={g('auth_method')}")
        if g("wallet_address"):
            parts.append(f"wallet={g('wallet_address')}")
        if g("has_username") is not None:
            parts.append(f"has_username={g('has_username')}")
    elif e == "session_ended":
        if g("reason"):
            parts.append(str(g("reason")))
        if g("cycles") is not None:
            parts.append(f"cycles={g('cycles')}")
        if g("break_seconds") is not None:
            parts.append(f"break={g('break_seconds')}s")
    elif e == "day_loop_started":
        if g("active_window"):
            parts.append(f"active={g('active_window')}")
        if g("rest_window"):
            parts.append(f"rest={g('rest_window')}")
    elif e == "day_loop_ended":
        if g("reason"):
            parts.append(str(g("reason")))
        if g("sessions") is not None:
            parts.append(f"sessions={g('sessions')}")
        if g("total_cycles") is not None:
            parts.append(f"cycles={g('total_cycles')}")
    elif e == "break_wait_started":
        if g("break_seconds") is not None:
            parts.append(f"wait={g('break_seconds')}s")
        if g("sessions_completed") is not None:
            parts.append(f"sessions={g('sessions_completed')}")
    elif e == "break_wait_finished":
        if g("sessions_completed") is not None:
            parts.append(f"sessions={g('sessions_completed')} → bắt đầu phiên kế")
    elif e == "world_channel_connected":
        if g("char_id"):
            parts.append(f"char={_short_id(g('char_id'))}")
    elif e == "human_side_action":
        if g("action"):
            parts.append(f"action={g('action')}")
    elif e == "human_idle_skip":
        if g("reason"):
            parts.append(str(g("reason")))
    elif e == "town_hub_routine":
        if g("status"):
            parts.append(str(g("status")))
        tended = g("tended")
        if isinstance(tended, list) and tended:
            parts.append(f"tended={','.join(str(x) for x in tended)}")
    elif e == "town_trip_start":
        parts.append(f"bag={g('bag_used')}/{g('bag_cap')} · junk={g('junk_items')} · need_bank={g('need_bank')}")
    elif e == "market_report_snapshot":
        parts.append(f"today={g('today')} · week={g('week')} · month={g('month')} · count={g('count')}")
    elif e == "market_listing_created":
        parts.append(f"{g('def_id')} ×{g('qty')} @ {g('total_price')}g (fee={g('fee')}g, floor={g('floor_total')}g)")
    elif e == "market_listing_sold":
        item_lbl = str(g("name") or g("def_id") or "?")
        def_s = str(g("def_id") or "")
        if def_s and def_s.lower() != item_lbl.lower():
            item_lbl = f"{item_lbl} ({def_s})"
        parts.append(f"{item_lbl} ×{g('qty') if g('qty') is not None else '?'} → +{g('gold') if g('gold') is not None else '?'}g")
        if g("unit_price") is not None:
            parts.append(f"({g('unit_price')}g/c)")
        if g("buyer"):
            parts.append(f"buyer={g('buyer')}")
        if g("char_name"):
            parts.append(str(g("char_name")))
    elif e == "market_events_acked":
        parts.append(f"events={g('event_ids')} · +{g('sold_gold')}g · expired={g('expired')}")
        if g("new_sales_recorded") is not None:
            parts.append(f"recorded={g('new_sales_recorded')}")
    elif e == "attributes_updated":
        if g("element"):
            parts.append(f"element={g('element')}")
        attrs = g("attributes")
        if isinstance(attrs, dict):
            non_zero = [f"{k}={v}" for k, v in attrs.items() if v]
            parts.append(", ".join(non_zero) if non_zero else json.dumps(attrs, ensure_ascii=False))
    elif e == "spell_upgraded":
        parts.append(f"spell={g('spell_id')}")
    elif e == "spell_upgrade_failed":
        parts.append(f"spell={g('spell_id')}")
        err_s = _parse_error_text(g("error"))
        if err_s:
            parts.append(err_s)
    elif e == "equipment_equipped":
        if g("slot"):
            parts.append(f"slot={g('slot')}")
        if g("item_id"):
            parts.append(f"item={_short_id(g('item_id'))}")
        if g("reason"):
            parts.append(str(g("reason")))
    elif e == "equipment_dismantle_failed":
        if g("item_id"):
            parts.append(f"item={_short_id(g('item_id'))}")
        err_s = _parse_error_text(g("error"))
        if err_s:
            parts.append(err_s)
    elif e == "dismantle_batch_done":
        parts.append(f"{g('count')} item → {g('dust')} dust (expected {g('expected_dust')}) @{g('map_id')}")
    elif e == "character_selected_for_session":
        parts.append(f"{g('name') or '?'} ({g('action') or '?'})")
        if g("reason"):
            parts.append(str(g("reason")))
        if g("alt_session_ratio") is not None:
            parts.append(f"alt_ratio={g('alt_session_ratio')}")
    elif e == "character_created":
        parts.append(f"{g('name') or '?'} · class={g('class_id') or '?'}")
    elif e == "bank_gold_deposited":
        parts.append(f"+{g('amount')}g")
        if g("bank_gold") is not None:
            parts.append(f"bank={g('bank_gold')}g")
    elif e == "achievement_claimed":
        parts.append(str(g("achievement_id") or "?"))
        if g("reward_gold"):
            parts.append(f"+{g('reward_gold')}g")
        if g("reward_xp"):
            parts.append(f"+{g('reward_xp')}xp")
    elif e == "consecutive_losses_guard":
        parts.append(f"losses={g('losses')}")
        if g("hp") is not None:
            parts.append(f"HP {g('hp')}/{g('max_hp')}")
    elif e == "consecutive_losses_cooldown_reset":
        parts.append(f"prev_losses={g('prev_losses')} · elapsed={g('elapsed_s')}s")
    elif e in ("cycle_error", "session_transient_error", "wallet_bridge_error"):
        if g("attempt") is not None:
            parts.append(f"attempt={g('attempt')}")
        if g("consecutive_errors") is not None:
            parts.append(f"consec_err={g('consecutive_errors')}")
        err_s = _parse_error_text(g("error"))
        if err_s:
            parts.append(err_s)
    elif e == "error_backoff_sleep":
        parts.append(f"consec_err={g('consecutive_errors')} · backoff={g('backoff_s')}s")
    elif e == "scheduler_paused":
        if g("reason"):
            parts.append(str(g("reason")))

    if not parts:
        skip = {"ts", "level", "event", "char_id", "character_id"}
        for k, v in ev.items():
            if k in skip or v is None or v == "":
                continue
            if k == "error":
                vs = _parse_error_text(v)
            elif isinstance(v, (dict, list)):
                vs = json.dumps(v, ensure_ascii=False)
            else:
                vs = str(v)
            parts.append(f"{k}={vs}")

    return " · ".join(str(x) for x in parts if x not in (None, ""))[:480]


def _load_all_events():
    """Read & cache all sanitized events from bot_events.jsonl (invalidated by mtime/size)."""
    try:
        st = LOGS.stat()
        sig = (st.st_mtime_ns, st.st_size)
    except Exception:
        return [], {}, [], {}, {}

    with _LOG_LOCK:
        if _LOG_CACHE["sig"] == sig:
            return (
                _LOG_CACHE["items"],
                _LOG_CACHE["levels"],
                _LOG_CACHE["event_types"],
                _LOG_CACHE["class_by_char"],
                _LOG_CACHE["attrs_by_char"],
            )

    items = []
    lv_counts: collections.Counter = collections.Counter()
    ev_counts: collections.Counter = collections.Counter()
    class_by_char: dict[str, str] = {}
    attrs_by_char: dict[str, dict] = {}

    try:
        with LOGS.open("rb") as fh:
            if st.st_size > _MAX_LOG_READ_BYTES:
                fh.seek(st.st_size - _MAX_LOG_READ_BYTES)
                fh.readline()  # align to next full line
            raw_text = fh.read().decode("utf-8", "replace")
        seq = 0
        for line in raw_text.splitlines():
            if not line.strip():
                continue
            try:
                obj = json.loads(line)
                if not isinstance(obj, dict):
                    continue
            except Exception:
                continue
            seq += 1
            san = _sanitize_event(obj)
            ev_name = str(san.get("event") or "")
            lv = _normalize_level(san.get("level"))
            ts_raw = san.get("ts")
            ts_num = _iso_ts(ts_raw)
            cid_full = san.get("char_id") or san.get("character_id") or ""
            cid_short = _short_id(cid_full, 8)
            det = _detail(san)

            if ev_name == "character_created" and cid_full and san.get("class_id"):
                class_by_char[str(cid_full)] = str(san.get("class_id"))
            elif ev_name == "attributes_updated" and cid_full and isinstance(san.get("attributes"), dict):
                attrs_by_char[str(cid_full)] = {
                    "element": san.get("element"),
                    "attributes": san.get("attributes"),
                    "at": ts_num,
                }

            lv_counts[lv] += 1
            ev_counts[ev_name] += 1
            raw_str = json.dumps(san, ensure_ascii=False)
            search_blob = f"{ev_name} {lv} {cid_short} {det} {raw_str}".lower()
            items.append({
                "seq": seq,
                "ts": ts_num,
                "ts_raw": ts_raw,
                "level": lv,
                "event": ev_name,
                "char_id": cid_short,
                "detail": det,
                "raw": san,
                "_search": search_blob,
            })
    except Exception:
        return [], {}, [], {}, {}

    levels_dict = dict(lv_counts)
    event_types = ev_counts.most_common()

    with _LOG_LOCK:
        _LOG_CACHE["sig"] = sig
        _LOG_CACHE["items"] = items
        _LOG_CACHE["levels"] = levels_dict
        _LOG_CACHE["event_types"] = event_types
        _LOG_CACHE["class_by_char"] = class_by_char
        _LOG_CACHE["attrs_by_char"] = attrs_by_char

    return items, levels_dict, event_types, class_by_char, attrs_by_char


def _public_event(item: dict, include_raw: bool = True) -> dict:
    d = {
        "seq": item["seq"],
        "ts": item["ts"],
        "ts_raw": item["ts_raw"],
        "level": item["level"],
        "event": item["event"],
        "char_id": item["char_id"],
        "detail": item["detail"],
    }
    if include_raw:
        d["raw"] = item["raw"]
    return d


def board_logs(
    offset: int = 0,
    limit: int = 200,
    level: str = "",
    event: str = "",
    q: str = "",
    order: str = "desc",
    since_seq: int = 0,
) -> dict:
    """Paginated & filterable full event log API for /api/board/logs.

    since_seq > 0 returns only events with seq > since_seq (incremental live tail),
    while total/total_all still reflect the full (filtered) counts.
    """
    now = time.time()
    offset = max(0, int(offset or 0))
    limit = max(1, min(1000, int(limit or 200)))
    lv_f = str(level or "").strip().upper()
    if lv_f == "WARNING":
        lv_f = "WARN"
    ev_f = str(event or "").strip()
    q_f = str(q or "").strip().lower()
    desc = str(order or "desc").strip().lower() != "asc"

    items, levels_all, event_types, _, _ = _load_all_events()
    total_all = len(items)

    # Filter while preserving chronological order, then slice according to order
    if lv_f or ev_f or q_f:
        filtered = []
        for it in items:
            if lv_f and it["level"] != lv_f:
                continue
            if ev_f and it["event"] != ev_f:
                continue
            if q_f and q_f not in it["_search"]:
                continue
            filtered.append(it)
    else:
        filtered = items

    total = len(filtered)
    latest_seq = items[-1]["seq"] if items else 0
    incremental = int(since_seq or 0) > 0
    if incremental:
        pool = [it for it in filtered if it["seq"] > int(since_seq)]
        if desc:
            page_slice = pool[-limit:][::-1]
        else:
            page_slice = pool[:limit]
        has_more = len(pool) > len(page_slice)
    else:
        if desc:
            # Newest first: index 0 is filtered[-1]
            end = total - offset
            start = max(0, end - limit)
            page_slice = filtered[start:end][::-1] if end > 0 else []
        else:
            page_slice = filtered[offset : offset + limit]
        has_more = (offset + len(page_slice)) < total

    events_out = [_public_event(it, include_raw=True) for it in page_slice]
    return {
        "now": now,
        "total_all": total_all,
        "total": total,
        "latest_seq": latest_seq,
        "incremental": incremental,
        "offset": offset,
        "limit": limit,
        "has_more": has_more,
        "levels": levels_all,
        "event_types": [[k, v] for k, v in event_types],
        "events": events_out,
    }


def board_payload():
    now = time.time()
    bs = _load(STATE / "bot_state.json")
    acc = _load(STATE / "account_state.json")
    sch = _load(STATE / "scheduler_state.json")
    mkt = _load(STATE / "market_state.json")
    gx = _load(GOLD_EXCHANGE_STATE)
    char_id = bs.get("active_character_id") or acc.get("main_character_id")
    cs = _load(STATE / "characters" / f"{char_id}.json") if char_id else {}
    merge = lambda k, d=None: bs.get(k, cs.get(k, d))

    all_evs, levels_all, _, class_by_char, attrs_by_char = _load_all_events()
    tl = [e for e in all_evs if e["ts"] is not None]
    recent_6h = [e for e in tl if now - e["ts"] <= 6 * 3600]

    # Character roster (main + alts) with per-character state and last-known names from events
    names_by_char: dict[str, str] = {}
    for e in all_evs:
        r = e.get("raw") or {}
        cid = r.get("character_id") or r.get("char_id")
        nm = r.get("name") or r.get("character_name")
        if cid and nm:
            names_by_char[str(cid)] = str(nm)
    if char_id and merge("active_character_name"):
        names_by_char[str(char_id)] = str(merge("active_character_name"))
    main_id_raw = acc.get("main_character_id")
    roster_ids: list[str] = []
    for cid in [main_id_raw] + list(acc.get("alt_character_ids") or []) + [char_id]:
        if cid and str(cid) not in roster_ids:
            roster_ids.append(str(cid))
    characters = []
    for cid in roster_ids:
        cst = _load(STATE / "characters" / f"{cid}.json")
        nm = names_by_char.get(cid) or ("Main" if cid == str(main_id_raw) else "Alt " + _short_id(cid, 4))
        w = int(cst.get("battles_won") or 0)
        l = int(cst.get("battles_lost") or 0)
        characters.append({
            "id": _short_id(cid, 8),
            "id_full": cid,
            "name": nm,
            "role": "main" if cid == str(main_id_raw) else "alt",
            "active": cid == str(char_id),
            "level": cst.get("last_level"),
            "xp": cst.get("last_xp"),
            "gold": cst.get("last_gold"),
            "hp": cst.get("last_hp"),
            "max_hp": cst.get("last_max_hp"),
            "energy": cst.get("last_energy"),
            "map_id": cst.get("last_map_id"),
            "battles_won": w,
            "battles_lost": l,
            "quests_completed": cst.get("quests_completed"),
            "tracked_quest": cst.get("tracked_quest_id") or None,
            "professions": cst.get("profession_levels") or {},
            "updated_at": _iso_ts(cst.get("updated_at")),
            "state_age_s": max(0, int(now - _iso_ts(cst.get("updated_at")))) if _iso_ts(cst.get("updated_at")) else None,
        })
    active_role = "main" if (char_id and str(char_id) == str(main_id_raw)) else "alt"
    main_id_short = _short_id(main_id_raw, 8)

    # Latest quest plan + recent quest events
    plans = [e for e in tl if e["event"] == "cycle_plan"]
    last_plan = None
    if plans:
        p = plans[-1]["raw"]
        lv_p = p.get("char_level")
        if lv_p is None and isinstance(p.get("level"), int):
            lv_p = p.get("level")
        p_char = p.get("char_id") or p.get("character_id")
        last_plan = {
            "at": plans[-1]["ts"],
            "char_id": _short_id(p_char, 8),
            "char_name": names_by_char.get(str(p_char)) if p_char else None,
            "plan_kind": p.get("plan_kind"),
            "quest_id": p.get("quest_id") or p.get("next_quest"),
            "monster_id": p.get("monster_id") or p.get("hunt_monster"),
            "map_id": p.get("map_id"),
            "target_map": p.get("target_map") or p.get("hunt_map"),
            "entity_id": p.get("entity_id"),
            "reason": p.get("reason"),
            "level": lv_p,
        }

    quest_events = [
        {**_public_event(e, include_raw=False),
         "char_name": names_by_char.get(str(e.get("char_id") or "")) or None}
        for e in reversed([e for e in tl if e["event"] in _QUEST_EVENT_SET][-20:])
    ]
    quest_claimed = [e for e in tl if e["event"] == "quest_claimed"][-15:]
    quests = [
        {
            "at": e["ts"],
            "quest_id": e["raw"].get("quest_id"),
            "gold": e["raw"].get("gold"),
            "xp": e["raw"].get("xp"),
            "char_id": _short_id(e["raw"].get("char_id"), 8),
            "char_name": names_by_char.get(str(e["raw"].get("char_id") or "")) or None,
        }
        for e in reversed(quest_claimed)
    ]

    # Battle: active + last terminal result (completed or aborted) paired with preceding battle_started
    starts = [e for e in tl if e["event"] == "battle_started"]
    comps = [e for e in tl if e["event"] == "battle_completed"]
    aborts = [e for e in tl if e["event"] == "battle_aborted"]
    active_battle = None
    if starts:
        st_ev = starts[-1]
        st_ts = st_ev["ts"] or 0
        term_ts = max([(e["ts"] or 0) for e in comps + aborts], default=0)
        if st_ts > term_ts and now - st_ts < 3600:
            sr = st_ev["raw"]
            s_char = sr.get("char_id")
            active_battle = {
                "at": st_ts,
                "elapsed_s": max(0, int(now - st_ts)),
                "char_id": _short_id(s_char, 8),
                "char_name": names_by_char.get(str(s_char or "")) or None,
                "encounter_id": sr.get("encounter_id"),
                "encounter_type": sr.get("encounter_type"),
                "group_size": sr.get("group_size"),
            }
    last_battle = None
    terminals = sorted(comps + aborts, key=lambda e: e["ts"] or 0)
    if terminals:
        c_ev = terminals[-1]
        cr = c_ev["raw"]
        matched_start = None
        for s_ev in reversed(starts):
            if (s_ev["ts"] or 0) <= (c_ev["ts"] or 0):
                matched_start = s_ev["raw"]
                break
        c_char = cr.get("char_id") or (matched_start or {}).get("char_id")
        last_battle = {
            "at": c_ev["ts"],
            "winner": cr.get("winner"),
            "aborted": c_ev["event"] == "battle_aborted",
            "reason": cr.get("reason") if c_ev["event"] == "battle_aborted" else None,
            "turns": cr.get("turns"),
            "char_id": _short_id(c_char, 8),
            "char_name": names_by_char.get(str(c_char or "")) or None,
            "encounter_id": (matched_start or {}).get("encounter_id") or cr.get("encounter_id"),
            "encounter_type": (matched_start or {}).get("encounter_type") or cr.get("encounter_type"),
            "group_size": (matched_start or {}).get("group_size") or cr.get("group_size"),
        }

    # Blacklist encounters (lost_encounters_until)
    raw_bl = merge("lost_encounters_until") or {}
    bl_active = []
    bl_expired = 0
    if isinstance(raw_bl, dict):
        for k, until_val in raw_bl.items():
            try:
                u = float(until_val)
            except Exception:
                continue
            rem = u - now
            if rem > 0:
                ks = str(k)
                kind, target = (ks.split(":", 1) if ":" in ks else ("raw", ks))
                bl_active.append({
                    "key": ks,
                    "kind": kind,
                    "target": target,
                    "until": u,
                    "remaining_s": int(rem),
                })
            else:
                bl_expired += 1
    bl_active.sort(key=lambda x: x["remaining_s"], reverse=True)

    # 6h battle & log summaries
    lv_6h = collections.Counter(e["level"] for e in recent_6h)
    ev_6h = collections.Counter(e["event"] for e in recent_6h)
    recent_battle_6h = {
        "won": sum(1 for e in recent_6h if e["event"] == "battle_completed" and e["raw"].get("winner") == "player"),
        "lost": sum(1 for e in recent_6h if e["event"] == "battle_completed" and e["raw"].get("winner") == "enemy"),
        "rejected": ev_6h.get("battle_cmd_rejected", 0),
        "skipped_bl": ev_6h.get("encounter_skipped_blacklisted", 0),
        "drifted": ev_6h.get("encounter_drifted_before_start", 0),
    }

    # Systemd & log summaries needed before alert classification
    sysd = _systemd_info()
    pid_alive, _bot_pid = _bot_lock_process_alive(STATE / "bot.lock")
    phase_info = compute_timer_phase(now, sysd, sch, bot_pid_alive=pid_alive)
    bot_updated_at = _iso_ts(merge("updated_at"))
    state_age_s = max(0, int(now - bot_updated_at)) if bot_updated_at else None

    all_warns = [e for e in tl if e["level"] == "WARN"]
    all_errs = [e for e in tl if e["level"] == "ERROR"]
    last_ok_evs = [
        e for e in tl
        if e["level"] == "INFO" and e["event"] in _HEALTHY_PROGRESS_EVENTS
    ]
    last_ok_event_ts = last_ok_evs[-1]["ts"] if last_ok_evs else None

    # Alerts & Health
    alerts = []
    errs_6h = [e for e in recent_6h if e["level"] == "ERROR"]
    warns_6h = [e for e in recent_6h if e["level"] == "WARN"]
    consec_err = int(merge("consecutive_errors") or 0)
    consec_loss = int(merge("consecutive_losses") or 0)
    err_info = classify_last_error(
        consec_err,
        merge("last_error"),
        last_error_at=merge("last_error_at"),
        last_error_cleared_at=merge("last_error_cleared_at"),
        service_info=sysd.get("service") if isinstance(sysd, dict) else None,
        last_error_event=all_errs[-1] if all_errs else None,
        bot_updated_at=bot_updated_at,
        last_ok_event_ts=last_ok_event_ts,
    )
    last_err_str = err_info["last_error"] or ""
    if consec_err:
        alerts.append({
            "level": "bad",
            "text": f"consecutive_errors={consec_err}: {last_err_str[:180]}",
        })
    if errs_6h:
        le = errs_6h[-1]
        if err_info["recent_error_resolved"] and not consec_err and not err_info["service_failed"]:
            alerts.append({
                "level": "info",
                "text": f"{len(errs_6h)} ERROR cũ trong 6h qua (đã khắc phục · consecutive_errors=0) — gần nhất: {le['event']} ({le['detail'][:120]})",
            })
        else:
            alerts.append({
                "level": "bad",
                "text": f"{len(errs_6h)} ERROR trong 6h gần nhất — gần nhất: {le['event']} ({le['detail'][:120]})",
            })
    if consec_loss >= 2:
        alerts.append({
            "level": "warn",
            "text": f"Cảnh báo thua liên tiếp: consecutive_losses={consec_loss} (guard sẽ heal/blacklist)",
        })
    elif consec_loss == 1:
        alerts.append({
            "level": "info",
            "text": f"Vừa thua 1 trận gần đây (consecutive_losses=1 · encounter: {merge('last_loss_encounter_id') or '?'})",
        })
    looping_10m = [
        e for e in recent_6h
        if e["event"] == "no_safe_encounter_available" and (now - e["ts"]) < 600
    ]
    if len(looping_10m) >= 5:
        alerts.append({
            "level": "warn",
            "text": f"Vòng lặp: no_safe_encounter_available lặp {len(looping_10m)} lần trong 10 phút gần đây",
        })
    if bl_active:
        alerts.append({
            "level": "info",
            "text": f"Đang blacklist {len(bl_active)} encounter/signature (bỏ qua tránh thua lại)",
        })
    if warns_6h:
        w = warns_6h[-1]
        alerts.append({
            "level": "warn",
            "text": f"WARN gần nhất (6h: {len(warns_6h)}): {w['event']} — {w['detail'][:140]}",
        })

    # Timer & Scheduler & Account
    sess_start = sch.get("session_started_at")
    sess_dur = sch.get("session_target_duration_s")
    sched = {
        "session_started_at": sess_start,
        "session_target_duration_s": sess_dur,
        "expected_end_at": (float(sess_start) + float(sess_dur)) if (sess_start and sess_dur) else None,
        "break_until": sch.get("break_until"),
        "total_sessions_today": sch.get("total_sessions_today"),
        "last_active_date": sch.get("last_active_date"),
        "last_action_at": sch.get("last_action_at"),
    }
    today = sch.get("last_active_date")
    day_sessions = (acc.get("daily_sessions_by_char") or {}).get(today or "", {})
    sessions_by_char = {}
    session_today = 0
    if isinstance(day_sessions, dict):
        for cid, cnt in day_sessions.items():
            c_int = int(cnt or 0)
            session_today += c_int
            sessions_by_char[_short_id(cid, 8)] = c_int

    # Market
    lm = mkt.get("listing_meta") or {}
    listings = []
    if isinstance(lm, dict):
        for lid, l in list(lm.items())[-30:]:
            if isinstance(l, dict):
                qty = l.get("qty")
                tp = l.get("total_price")
                unit_p = round(float(tp) / float(qty), 2) if (tp is not None and qty) else None
                listings.append({
                    "id": _short_id(lid, 8),
                    "def_id": l.get("def_id"),
                    "qty": qty,
                    "total_price": tp,
                    "unit_price": unit_p,
                    "listed_at": l.get("listed_at"),
                    "reprice_count": l.get("reprice_count", 0),
                })

    raw_pc = mkt.get("price_cache") or {}
    price_cache = []
    if isinstance(raw_pc, dict):
        for def_id, pv in raw_pc.items():
            if not isinstance(pv, dict):
                continue
            q = pv.get("quote") if isinstance(pv.get("quote"), dict) else None
            price_cache.append({
                "def_id": str(def_id),
                "fetched_at": pv.get("fetched_at"),
                "lowest": pv.get("lowest"),
                "week": pv.get("week"),
                "month": pv.get("month"),
                "volume": pv.get("volume"),
                "quote": {
                    "ok": q.get("ok"),
                    "target_total": q.get("target_total"),
                    "floor_total": q.get("floor_total"),
                    "reason": q.get("reason") or "",
                } if q else None,
            })
    price_cache.sort(key=lambda x: float(x.get("fetched_at") or 0), reverse=True)

    raw_cskip = mkt.get("craft_skip_until") or {}
    craft_skip_active = []
    if isinstance(raw_cskip, dict):
        for k, until_val in raw_cskip.items():
            try:
                u = float(until_val)
            except Exception:
                continue
            if u > now:
                craft_skip_active.append({"item": str(k), "until": u, "remaining_s": int(u - now)})

    raw_sh = mkt.get("sales_history") or []
    sales_history = []
    sales_history_gold = 0
    if isinstance(raw_sh, list):
        for s in raw_sh:
            if not isinstance(s, dict):
                continue
            ts_val = _iso_ts(s.get("ts") if s.get("ts") is not None else s.get("time"))
            try:
                qty_val = int(s.get("qty") or 1)
            except Exception:
                qty_val = 1
            try:
                tg_val = int(s.get("total_gold") if s.get("total_gold") is not None else (s.get("gold") or 0))
            except Exception:
                tg_val = 0
            sales_history_gold += max(0, tg_val)
            up_val = s.get("unit_price")
            if up_val is None and qty_val > 0:
                u = round(float(tg_val) / float(qty_val), 2)
                up_val = int(u) if u == int(u) else u
            buyer_raw = s.get("buyer")
            buyer_clean = (
                _redact_text(str(buyer_raw).strip())
                if (isinstance(buyer_raw, str) and buyer_raw.strip())
                else None
            )
            sales_history.append({
                "ts": ts_val,
                "time": s.get("time") or None,
                "event_id": _short_id(s.get("event_id"), 8),
                "listing_id": _short_id(s.get("listing_id"), 8),
                "def_id": s.get("def_id") or None,
                "name": _redact_text(str(s.get("name") or s.get("def_id") or "unknown")),
                "qty": qty_val,
                "total_gold": tg_val,
                "unit_price": up_val,
                "buyer": buyer_clean,
                "char_id": _short_id(s.get("char_id"), 8),
                "char_name": _redact_text(str(s.get("char_name") or "")) or None,
            })
    sales_history.sort(key=lambda x: float(x.get("ts") or 0), reverse=True)
    sales_history_total_raw = mkt.get("sales_history_total")
    try:
        sales_history_total = (
            int(sales_history_total_raw) if sales_history_total_raw is not None else len(sales_history)
        )
    except Exception:
        sales_history_total = len(sales_history)
    if sales_history_total < len(sales_history):
        sales_history_total = len(sales_history)

    # DAWN Gold Exchange history (V3.6 automation)
    gx_listings = []
    gx_sales = []
    gx_is_dict = isinstance(gx, dict)
    if gx_is_dict:
        for x in (gx.get("listings") or [])[:50]:
            if not isinstance(x, dict):
                continue
            ts_l = _iso_ts(x.get("listed_at"))
            gx_listings.append({
                "id": _short_id(x.get("id"), 8),
                "listed_at": ts_l,
                "time": x.get("time"),
                "gold": x.get("gold"),
                "price": x.get("price"),
                "unit_price": x.get("unit_price"),
                "floor_unit_at_listing": x.get("floor_unit_at_listing"),
                "status": x.get("status") or "open",
                "status_at": _iso_ts(x.get("status_at")),
                "sold_at": _iso_ts(x.get("sold_at")),
                "fee_dawn": x.get("fee_dawn"),
                "net_dawn": x.get("net_dawn"),
                "cancel_reason": _redact_text(str(x.get("cancel_reason")))[:80] if x.get("cancel_reason") else None,
            })
        for s in (gx.get("sales") or [])[:50]:
            if not isinstance(s, dict):
                continue
            gx_sales.append({
                "id": _short_id(s.get("id"), 8),
                "sold_at": _iso_ts(s.get("sold_at")),
                "time": s.get("time"),
                "gold": s.get("gold"),
                "price": s.get("price"),
                "unit_price": s.get("unit_price"),
                "fee_dawn": s.get("fee_dawn"),
                "net_dawn": s.get("net_dawn"),
            })
        gx_listings.sort(key=lambda x: float(x.get("listed_at") or 0), reverse=True)
        gx_sales.sort(key=lambda x: float(x.get("sold_at") or 0), reverse=True)
    gx_last_error = None
    if gx_is_dict and gx.get("last_error"):
        _gxe = _redact_text(str(gx.get("last_error")))
        _gxe = re.sub(r"Bearer\s+[A-Za-z0-9._\-+/=]+", "Bearer [redacted]", _gxe, flags=re.IGNORECASE)
        _gxe = re.sub(r"\beyJ[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{4,}\b", "[jwt-redacted]", _gxe)
        gx_last_error = _gxe[:200]
    gx_paused = bool(gx.get("paused")) if gx_is_dict else False
    gx_cd_until = _iso_ts(gx.get("reprice_cooldown_until")) if gx_is_dict else None
    gx_cd_rem = max(0, int(gx_cd_until - now)) if (gx_cd_until and gx_cd_until > now) else 0
    gx_sw_until = _iso_ts(gx.get("sale_wait_until")) if gx_is_dict else None
    gx_sw_rem = max(0, int(gx_sw_until - now)) if (gx_sw_until and gx_sw_until > now) else 0
    gx_floor_spike = bool(gx.get("floor_spike")) if gx_is_dict else False
    gx_anom_raw = gx.get("floor_anomaly") if gx_is_dict and isinstance(gx.get("floor_anomaly"), dict) else None
    gx_anom = (
        {
            "drop_pct": gx_anom_raw.get("drop_pct"),
            "prev_floor": gx_anom_raw.get("prev_floor"),
            "candidate_floor": gx_anom_raw.get("candidate_floor"),
            "confirm_ticks": gx_anom_raw.get("confirm_ticks"),
            "required_ticks": gx_anom_raw.get("required_ticks"),
            "support_gold": gx_anom_raw.get("support_gold"),
            "detected_at": _iso_ts(gx_anom_raw.get("detected_at")),
        }
        if gx_anom_raw
        else None
    )
    gx_missing_count = (
        len(gx.get("missing_orders") or {})
        if gx_is_dict and isinstance(gx.get("missing_orders"), dict)
        else 0
    )
    gx_payload = {
        "bank_gold": gx.get("bank_gold") if gx_is_dict else None,
        "balance_dawn": gx.get("balance_dawn") if gx_is_dict else None,
        "floor_unit": gx.get("floor_unit") if gx_is_dict else None,
        "target_unit": gx.get("target_unit") if gx_is_dict else None,
        "fee_bps": gx.get("fee_bps") if gx_is_dict else None,
        "paused": gx_paused,
        "reprice_cooldown_until": gx_cd_until,
        "cooldown_remaining_s": gx_cd_rem,
        "sale_wait_until": gx_sw_until,
        "sale_wait_remaining_s": gx_sw_rem,
        "floor_spike": gx_floor_spike,
        "floor_anomaly": gx_anom,
        "missing_count": gx_missing_count,
        "last_sync_at": _iso_ts(gx.get("last_sync_at")) if gx_is_dict else None,
        "last_error": gx_last_error,
        "last_error_at": _iso_ts(gx.get("last_error_at")) if gx_is_dict else None,
        "listings": gx_listings[:30],
        "listings_count": len(gx.get("listings") or []) if gx_is_dict else 0,
        "sales": gx_sales[:30],
        "sales_count": len(gx.get("sales") or []) if gx_is_dict else 0,
        "open_count": sum(1 for x in (gx.get("listings") or []) if isinstance(x, dict) and (x.get("status") or "open") == "open") if gx_is_dict else 0,
    }
    if gx_paused:
        alerts.append({"level": "warn", "text": "Gold Exchange đang tạm dừng (paused)"})
    elif gx_anom:
        alerts.append({
            "level": "bad",
            "text": f"Gold Exchange: chặn sụt sàn bất thường (-{gx_anom.get('drop_pct')}%, {gx_anom.get('prev_floor')} → {gx_anom.get('candidate_floor')})",
        })
    elif gx_last_error:
        alerts.append({"level": "bad", "text": f"Gold Exchange lỗi: {gx_last_error[:140]}"})

    market = {
        "listings": listings,
        "listing_count": len(listings),
        "sales_total_gold": mkt.get("sales_total_gold", 0),
        "fees_total_gold": mkt.get("fees_total_gold", 0),
        "sales_history": sales_history[:50],
        "sales_history_count": len(sales_history),
        "sales_history_total": sales_history_total,
        "sales_history_gold": sales_history_gold,
        "gold_exchange": gx_payload,
        "last_sync_at": mkt.get("last_market_sync_at"),
        "updated_at": _iso_ts(mkt.get("updated_at")),
        "crafts_count": mkt.get("crafts_completed_count", 0),
        "crafts_est_profit": mkt.get("crafts_estimated_profit_gold", 0),
        "crafts_fee_spent": mkt.get("crafts_total_gold_fee_spent", 0),
        "craft_session_gold_spent": mkt.get("craft_session_gold_spent", 0),
        "craft_skip_active": craft_skip_active,
        "price_cache": price_cache[:12],
        "price_cache_count": len(price_cache),
    }

    # Dungeon cooldowns active
    raw_dcds = merge("dungeon_cooldown_until") or {}
    dungeon_cds = []
    if isinstance(raw_dcds, dict):
        for dk, du in raw_dcds.items():
            try:
                u = float(du)
            except Exception:
                continue
            if u > now:
                dungeon_cds.append({"dungeon": str(dk), "until": u, "remaining_s": int(u - now)})

    # Bot stats & derived metrics
    won = int(merge("battles_won") or 0)
    lost = int(merge("battles_lost") or 0)
    hp = merge("last_hp")
    max_hp = merge("last_max_hp")
    hp_pct = round((float(hp) / float(max_hp)) * 100, 1) if (hp is not None and max_hp) else None
    win_rate = round((won / (won + lost)) * 100, 1) if (won + lost) > 0 else None

    smithy_cd = merge("smithy_cooldown_until") or 0
    smithy_cd_rem = max(0, int(float(smithy_cd) - now)) if smithy_cd else 0
    dkey_cd = merge("dungeon_key_recover_cooldown_until") or 0
    dkey_cd_rem = max(0, int(float(dkey_cd) - now)) if dkey_cd else 0

    log_size = LOGS.stat().st_size if LOGS.exists() else 0

    actions_preview = [_public_event(e, include_raw=False) for e in reversed(all_evs[-50:])]

    return {
        "now": now,
        "bot": {
            "name": merge("active_character_name"),
            "role": active_role,
            "is_alt": active_role == "alt",
            "main_id": main_id_short,
            "id": _short_id(char_id, 8),
            "class_id": merge("class_id") or class_by_char.get(str(char_id or ""), None),
            "auth_mode": bs.get("auth_mode"),
            "registration_status": bs.get("registration_status"),
            "level": merge("last_level"),
            "xp": merge("last_xp"),
            "gold": merge("last_gold"),
            "bank_gold": merge("last_bank_gold") if merge("last_bank_gold") is not None else acc.get("bank_gold_snapshot"),
            "hp": hp,
            "max_hp": max_hp,
            "hp_pct": hp_pct,
            "energy": merge("last_energy"),
            "map_id": merge("last_map_id"),
            "battles_won": won,
            "battles_lost": lost,
            "win_rate": win_rate,
            "quests_completed": merge("quests_completed"),
            "crafts": merge("crafts_completed"),
            "gathers": merge("gather_nodes_harvested"),
            "achievements": merge("achievements_claimed"),
            "items_dismantled": merge("items_dismantled"),
            "total_dust_dismantled": merge("total_dust_dismantled"),
            "professions": merge("profession_levels") or {},
            "attributes": attrs_by_char.get(str(char_id or ""), None),
            "tracked_quest": merge("tracked_quest_id"),
            "consecutive_errors": consec_err,
            "consecutive_losses": consec_loss,
            "last_error": err_info["last_error"],
            "last_error_active": err_info["last_error_active"],
            "last_error_stale": err_info["last_error_stale"],
            "last_error_status": err_info["last_error_status"],
            "last_error_at": err_info["last_error_at"],
            "last_error_cleared_at": err_info["last_error_cleared_at"],
            "smithy_mode": merge("smithy_mode"),
            "smithy_cooldown_until": smithy_cd if smithy_cd_rem > 0 else 0,
            "smithy_cooldown_rem_s": smithy_cd_rem,
            "last_town_trip_at": merge("last_town_trip_at") or None,
            "dungeon_rooms_cleared": merge("dungeon_rooms_cleared"),
            "dungeon_runs_completed": merge("dungeon_runs_completed"),
            "dungeon_runs_failed": merge("dungeon_runs_failed"),
            "dungeon_last_gate_reason": merge("dungeon_last_gate_reason") or "",
            "dungeon_cooldowns": dungeon_cds,
            "dungeon_key_recover_rem_s": dkey_cd_rem,
            "last_loss_at": merge("last_loss_at") or None,
            "last_loss_encounter_id": merge("last_loss_encounter_id") or None,
            "loss_guard_handled_at": merge("loss_guard_handled_at") or None,
            "updated_at": bot_updated_at,
            "state_age_s": state_age_s,
        },
        "characters": characters,
        "blacklist": {
            "active": bl_active,
            "expired_count": bl_expired,
            "total": len(bl_active) + bl_expired,
        },
        "last_plan": last_plan,
        "battle": {
            "active": active_battle,
            "last": last_battle,
            "recent_6h": recent_battle_6h,
        },
        "quests": quests,
        "quest_events": quest_events,
        "timer": {
            **sysd,
            **phase_info,
            "scheduler": sched,
            "sessions_today": session_today,
            "sessions_by_char": sessions_by_char,
            "alt_count": len(acc.get("alt_character_ids") or []),
            "main_id": _short_id(acc.get("main_character_id"), 8),
            "last_alt_created_at": acc.get("last_alt_created_at") or None,
            "account_updated_at": _iso_ts(acc.get("updated_at")),
        },
        "phase": phase_info["phase"],
        "next_session_at": phase_info["next_session_at"],
        "next_session_source": phase_info["next_session_source"],
        "market": market,
        "health": {
            "bot_state_updated_at": bot_updated_at,
            "state_age_s": state_age_s,
            "account_updated_at": _iso_ts(acc.get("updated_at")),
            "scheduler_mtime": _file_mtime(STATE / "scheduler_state.json"),
            "market_updated_at": _iso_ts(mkt.get("updated_at")),
            "log_mtime": _file_mtime(LOGS),
            "log_size_bytes": log_size,
            "log_levels_all": levels_all,
            "log_levels_6h": dict(lv_6h),
            "top_events_6h": [[k, v] for k, v in ev_6h.most_common(8)],
            "last_warn": _public_event(all_warns[-1], include_raw=False) if all_warns else None,
            "last_error_event": _public_event(all_errs[-1], include_raw=False) if all_errs else None,
            "last_error_event_resolved": err_info["recent_error_resolved"],
            "active_blacklist_count": len(bl_active),
            "loop_no_safe_10m": len(looping_10m),
        },
        "actions": actions_preview,
        "alerts": alerts,
        "event_count_total": len(all_evs),
    }


PAGE = r"""<!doctype html><html lang="vi"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<link rel="icon" type="image/svg+xml" href="/static/logo.svg">
<title>DawnGlass — Live Status</title>
<link rel="stylesheet" href="/static/ui.css">
<style>
:root{
  --accent:#34d399;--accent2:#22d3ee;--accent-rgb:52,211,153;--accent2-rgb:34,211,238;
  --tabs-reserve:62px;
}

/* Giữ nguyên #tabs nổi đáy từ ui.css; thu gọn dải fade dưới đáy để không làm mờ dải Log */
body::after{height:58px;background:linear-gradient(180deg,transparent,rgba(5,7,12,.88) 72%)}

/* ── Header gọn, tối ưu không gian dọc ── */
.top{padding:clamp(6px,0.55vw,9px) clamp(10px,1vw,18px);gap:6px 12px}
.brand{display:flex;align-items:baseline;gap:10px;min-width:0;flex:1 1 260px}
.top h1{font-size:clamp(13.5px,0.85vw,15.5px);margin:0;letter-spacing:.07em;white-space:nowrap;flex:0 0 auto}
.top .sub{color:var(--dim);font-size:var(--f12);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0}
.hright{gap:6px;padding:0;flex-wrap:nowrap}
.pill{min-height:28px;padding:3px 10px;font-size:12px}
button.ghost{min-height:28px;padding:5px 10px;font-size:12px}
#clock{color:inherit;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}

/* ── Container fluid ── */
.wrap{width:100%;max-width:2600px;margin:0 auto;padding:clamp(6px,0.6vw,10px) clamp(10px,0.9vw,16px) 74px}

/* ── KPI strip (auto-fit responsive) ── */
.kpis{display:grid;grid-template-columns:repeat(auto-fit,minmax(clamp(165px,14.2vw,240px),1fr));gap:clamp(6px,0.55vw,9px)}
.kpi{position:relative;background:var(--glass);border:1px solid var(--bd);border-radius:var(--r2);padding:7px 11px;min-width:0;display:flex;flex-direction:column;justify-content:center;gap:2px;transition:border-color var(--t) ease-out,transform var(--t) var(--ease)}
.kpi:hover{border-color:var(--bd2);transform:translateY(var(--lift))}
.kpi .lb{display:flex;align-items:center;justify-content:space-between;gap:5px;font-size:11px;letter-spacing:.06em;text-transform:uppercase;color:var(--dim);font-weight:600;line-height:1.2}
.kpi .kv-row{display:flex;align-items:baseline;justify-content:space-between;gap:8px;min-width:0}
.kpi b{font-size:clamp(16px,1.05vw,20px);font-weight:650;line-height:1.18;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:0 0 auto;color:var(--txt)}
.kpi small{color:var(--dim);font-size:11.5px;line-height:1.25;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0}
.kpi .hp-wrap{display:flex;align-items:center;gap:8px;margin-top:2px}
.bar{display:block;flex:1 1 auto;height:5px;border-radius:99px;background:rgba(255,255,255,.08);overflow:hidden}
.bar>i{display:block;height:100%;border-radius:99px;background:linear-gradient(90deg,var(--accent),var(--accent2));transition:width .5s var(--ease)}
.bar.low>i{background:linear-gradient(90deg,#f59e0b,#ef4444)}

/* ── Alerts Ribbon (1 dòng gọn + modal xem đủ khi nhiều) ── */
#alerts{display:flex;align-items:center;gap:6px;margin-top:6px;min-height:0;flex-wrap:nowrap;overflow:hidden}
#alerts:empty{display:none;margin:0}
.alert{display:inline-flex;gap:6px;align-items:center;padding:4px 10px;border-radius:var(--r1);font-size:12px;line-height:1.25;margin:0;background:rgba(251,191,36,.08);border:1px solid rgba(251,191,36,.32);color:#ffe0a3;min-width:0;max-width:100%;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;flex:0 1 auto;cursor:pointer;transition:border-color var(--t),background var(--t)}
.alert:hover{border-color:rgba(251,191,36,.65)}
.alert .atxt{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.alert.bad{background:rgba(248,113,113,.1);border-color:rgba(248,113,113,.4);color:#ffb3b3}
.alert.bad:hover{border-color:rgba(248,113,113,.75)}
.alert.info{background:rgba(34,211,238,.08);border-color:rgba(34,211,238,.32);color:#bae6fd}
.alert.info:hover{border-color:rgba(34,211,238,.65)}
.alert-more{flex:0 0 auto;padding:4px 9px;border-radius:var(--r1);font:600 11px var(--sans);border:1px solid var(--bd2);background:var(--glass2);color:var(--txt);cursor:pointer;white-space:nowrap}
.alert-more:hover{border-color:var(--accent);color:#fff}

/* ── Phương án B: Bento 3 cột trên + Dải Log ngang ở đáy ── */
.bento{display:flex;flex-direction:column;gap:clamp(8px,0.65vw,10px);margin-top:clamp(7px,0.6vw,9px);min-height:0}
.top-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,clamp(380px,28vw,540px)),1fr));gap:clamp(8px,0.7vw,10px);align-items:stretch;min-width:0;min-height:0}
.bcol{display:flex;flex-direction:column;gap:clamp(8px,0.65vw,10px);min-width:0;min-height:0}

.card{background:var(--glass);border:1px solid var(--bd);border-radius:var(--r2);padding:9px 12px;min-width:0;box-shadow:var(--sh);display:flex;flex-direction:column;min-height:0}
.card-hd{display:flex;align-items:center;justify-content:space-between;gap:8px;margin:0 0 6px;padding-bottom:5px;border-bottom:1px solid var(--hair);flex:0 0 auto}
.card h2{font-size:13.5px;margin:0;letter-spacing:.03em;color:var(--txt);display:flex;align-items:center;gap:6px;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.card h3{font-size:10.8px;color:var(--dim);font-weight:650;margin:7px 0 3px;text-transform:uppercase;letter-spacing:.06em;display:flex;align-items:center;gap:5px;flex:0 0 auto}
.card-body{display:flex;flex-direction:column;min-height:0;flex:1 1 auto;overflow:hidden}
.card-body.scroll-y{overflow-y:auto;scrollbar-width:thin;scrollbar-color:rgba(255,255,255,.18) transparent}

.row{display:flex;justify-content:space-between;align-items:baseline;gap:8px;padding:2.5px 0;font-size:12px;line-height:1.36;color:var(--mut);border-bottom:1px dashed rgba(255,255,255,.045);flex:0 0 auto}
.row:last-child{border-bottom:0}
.row .rk{color:var(--dim);flex:0 0 auto;display:inline-flex;align-items:center;gap:4px;white-space:nowrap}
.row b{font-weight:550;color:var(--txt);text-align:right;overflow-wrap:anywhere;min-width:0}
.mono{font-family:var(--mono)}
.muted{color:var(--dim)}

/* ── Compact Roster (1 dòng gọn khi đủ rộng, tự xuống dòng khi hẹp; không bị flex-shrink bóp mất) ── */
.roster{display:flex;flex-direction:column;gap:3.5px;margin:3px 0 4px;flex:0 0 auto;max-height:112px;overflow-y:auto;scrollbar-width:thin;scrollbar-color:rgba(255,255,255,.18) transparent}
.charline{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;background:rgba(255,255,255,.025);border:1px solid var(--hair);border-radius:6px;padding:4px 7px;font-size:11.5px;line-height:1.3;flex:0 0 auto}
.charline.active-ch{border-color:rgba(var(--accent-rgb),.34);background:rgba(var(--accent-rgb),.05)}
.charline .ch-n{display:inline-flex;gap:5px;align-items:center;white-space:nowrap;flex:0 0 auto}
.charline .ch-s{font-size:11px;color:var(--mut);text-align:right;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:1 1 200px}

/* ── Badges & Chips ── */
.badge{display:inline-flex;align-items:center;gap:3px;padding:1px 6.5px;border-radius:99px;font-size:11px;line-height:1.32;border:1px solid var(--bd2);margin:0 2px 0 0;color:var(--mut);white-space:nowrap}
.badge.ok{color:#9fe6ba;border-color:rgba(74,222,128,.35);background:rgba(74,222,128,.08)}
.badge.bad{color:#ffb3b3;border-color:rgba(248,113,113,.4);background:rgba(248,113,113,.09)}
.badge.warn{color:#ffe0a3;border-color:rgba(251,191,36,.4);background:rgba(251,191,36,.09)}
.badge.info{color:#bae6fd;border-color:rgba(34,211,238,.35);background:rgba(34,211,238,.08)}
.chips{display:flex;flex-wrap:wrap;gap:4px;margin-top:3px;flex:0 0 auto}

/* 6-in-1 stat-grid: 1 hàng ngang ở màn rộng, tự co 3×2 hoặc 2×3 ở màn nhỏ */
.stat-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(clamp(74px,4.6vw,96px),1fr));gap:4px;margin-top:3px;flex:0 0 auto}
.mini{background:rgba(255,255,255,.025);border:1px solid var(--hair);border-radius:6px;padding:4px 5px;text-align:center;min-width:0}
.mini .ml{font-size:10.5px;color:var(--dim);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.mini .mv{font-size:13.5px;font-weight:650;color:var(--txt);line-height:1.2;margin-top:1px}

/* ── Sub-lists (Quest, Blacklist, Market) cuộn nội bộ thanh mảnh ── */
.sublist{display:flex;flex-direction:column;gap:2.5px;max-height:clamp(150px,19vh,210px);overflow-y:auto;margin-top:3px;min-height:0;scrollbar-width:thin;scrollbar-color:rgba(255,255,255,.18) transparent}
.srow{display:flex;justify-content:space-between;align-items:baseline;gap:6px;font-size:11.5px;line-height:1.32;padding:3px 7px;border-radius:5px;background:rgba(255,255,255,.022);border:1px solid var(--hair);flex:0 0 auto}
.srow .sl{color:var(--txt);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0;flex:1 1 auto}
.srow .sl.wrap2{white-space:normal;overflow-wrap:anywhere}
.srow .sr{color:var(--dim);white-space:nowrap;flex:0 0 auto;font-size:11px;text-align:right}
.errbox{margin-top:5px;padding:5px 8px;border-radius:6px;background:rgba(248,113,113,.08);border:1px solid rgba(248,113,113,.28);color:#fecaca;font-size:11.5px;line-height:1.35;overflow-wrap:anywhere;flex:0 0 auto}
.errbox.stale{background:rgba(255,255,255,.025);border-color:var(--hair);color:var(--dim)}
.errbox.gx-err{margin-top:3px;padding:3px 7px;font-size:11px;line-height:1.3}

/* Market 3-pane responsive layout (Listings + Price cache trên 2 cột, Đã bán thành công trải full-width bên dưới; tự gập 1 cột khi hẹp) */
.mkt-split{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:8px;margin-top:4px;min-height:0;flex:1 1 auto}
.mkt-pane{display:flex;flex-direction:column;min-height:0;min-width:0}
.mkt-pane.mkt-sold{grid-column:auto}
.mkt-pane h3{margin-top:3px;flex-wrap:wrap}
.mkt-pane .sold-gold{color:#9fe6ba;font-weight:650}

/* ── Tooltip (accessible + mobile tap, luôn nổi trên mọi modal) ── */
.info-btn{display:inline-flex;align-items:center;justify-content:center;width:15px;height:15px;padding:0;border-radius:50%;border:1px solid var(--bd2);background:rgba(255,255,255,.04);color:var(--dim);font:600 9.5px/1 var(--sans);cursor:pointer;flex:0 0 auto;vertical-align:middle;transition:color var(--t),border-color var(--t),background var(--t)}
.info-btn:hover,.info-btn:focus-visible,.info-btn[aria-expanded="true"]{color:#fff;border-color:var(--accent);background:rgba(var(--accent-rgb),.22);outline:none}
#tip-pop{position:fixed;z-index:240;max-width:min(330px,calc(100vw - 24px));padding:8px 11px;border-radius:var(--r1);background:var(--tip-bg);border:1px solid rgba(var(--accent-rgb),.48);color:var(--txt);font-size:12px;line-height:1.46;box-shadow:0 14px 36px rgba(0,0,0,.8);pointer-events:auto;display:none}
#tip-pop.show{display:block}
#tip-pop .tip-src{display:block;margin-top:4px;font-size:11px;color:var(--accent2);font-family:var(--mono)}

/* ── Horizontal Bottom Log Strip (8–10 dòng trực diện + Modal Mở rộng) ── */
.log-card{margin:0;padding:8px 11px}
.log-head{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;padding-bottom:6px;margin-bottom:5px;border-bottom:1px solid var(--hair);flex:0 0 auto}
.log-title{display:inline-flex;align-items:center;gap:6px;flex:0 0 auto}
.log-bar{display:flex;flex-wrap:wrap;gap:5px;align-items:center;flex:1 1 auto;justify-content:flex-end;min-width:0}
.log-bar select,.log-bar input[type="search"]{background:rgba(0,0,0,.35);color:var(--txt);border:1px solid var(--bd2);border-radius:6px;padding:3.5px 8px;font:11.5px var(--sans);min-height:26px}
.log-bar input[type="search"]{flex:1 1 170px;max-width:300px;min-width:120px}
.log-bar select{max-width:210px}
.lv-pills{display:inline-flex;gap:3px;flex-wrap:wrap}
.lv-btn{padding:4px 8px;border-radius:99px;font:600 11px/1 var(--sans);border:1px solid var(--bd2);background:var(--glass);color:var(--mut);cursor:pointer;min-height:25px;transition:all var(--t);white-space:nowrap}
.lv-btn:hover{border-color:var(--accent);color:#fff}
.lv-btn.on{background:rgba(var(--accent-rgb),.2);border-color:var(--accent);color:#fff}
.lv-btn.lv-WARN.on{background:rgba(251,191,36,.2);border-color:rgba(251,191,36,.6);color:#ffe0a3}
.lv-btn.lv-ERROR.on{background:rgba(248,113,113,.22);border-color:rgba(248,113,113,.6);color:#ffb3b3}

.evlist{height:clamp(224px,24vh,268px);overflow-y:auto;border:1px solid var(--hair);border-radius:var(--r1);background:rgba(0,0,0,.24);scrollbar-width:thin;scrollbar-color:rgba(255,255,255,.22) transparent;min-height:0}
.ev{padding:3.5px 8px;border-bottom:1px solid var(--hair);font-size:11.5px;line-height:1.38}
.ev:last-child{border-bottom:0}
.ev:hover{background:rgba(255,255,255,.03)}
.ev-top{display:flex;gap:7px;align-items:baseline;flex-wrap:nowrap;min-width:0}
.ev .seq{font-family:var(--mono);font-size:10.5px;color:rgba(169,180,194,.62);flex:0 0 auto;min-width:30px}
.ev .t{font-family:var(--mono);color:var(--dim);flex:0 0 auto;font-size:11px;white-space:nowrap}
.ev .lv{flex:0 0 auto;min-width:40px;text-align:center;font-size:10px;font-weight:700;border-radius:4px;padding:0.5px 4px;border:1px solid var(--bd);color:var(--mut)}
.ev .lv.INFO{color:#bae6fd;border-color:rgba(34,211,238,.28);background:rgba(34,211,238,.07)}
.ev .lv.WARN{color:#ffd58a;border-color:rgba(251,191,36,.4);background:rgba(251,191,36,.09)}
.ev .lv.ERROR{color:#ffb3b3;border-color:rgba(248,113,113,.45);background:rgba(248,113,113,.12)}
.ev .en{color:var(--txt);font-family:var(--mono);font-size:11.5px;font-weight:600;white-space:nowrap;flex:0 0 auto;max-width:240px;overflow:hidden;text-overflow:ellipsis}
.ev .dt{color:var(--mut);overflow:hidden;text-overflow:ellipsis;white-space:nowrap;flex:1 1 auto;min-width:0}
.ev .raw-btn{margin-left:auto;padding:1px 6px;border-radius:4px;border:1px solid var(--bd);background:transparent;color:var(--dim);font:10.5px var(--mono);cursor:pointer;flex:0 0 auto}
.ev .raw-btn:hover,.ev .raw-btn[aria-expanded="true"]{color:#fff;border-color:var(--accent2);background:rgba(var(--accent2-rgb),.15)}
.ev-raw{margin:5px 0 2px;padding:7px 9px;border-radius:5px;background:rgba(0,0,0,.5);border:1px solid var(--hair);color:#cbd5e1;font:11px/1.44 var(--mono);white-space:pre-wrap;word-break:break-word;overflow-x:auto}

.log-foot{display:flex;flex-wrap:wrap;gap:6px 10px;align-items:center;justify-content:space-between;margin-top:5px;font-size:11.5px;color:var(--dim);flex:0 0 auto}
.log-foot-l{display:inline-flex;align-items:center;gap:6px;flex-wrap:wrap;min-width:0}
.log-foot-r{display:inline-flex;align-items:center;gap:5px;flex-wrap:wrap}
.btn-sm{padding:4px 9px;border-radius:6px;font:550 11.5px/1 var(--sans);border:1px solid var(--bd2);background:var(--glass);color:var(--txt);cursor:pointer;min-height:25px;transition:all var(--t);white-space:nowrap}
.btn-sm:hover:not(:disabled){border-color:var(--accent);background:rgba(var(--accent-rgb),.15)}
.btn-sm:disabled{opacity:.45;cursor:not-allowed}
.btn-sm.pri{border-color:rgba(var(--accent-rgb),.5);background:rgba(var(--accent-rgb),.16);color:#d1fae5}
.empty{color:var(--dim);font-size:12px;padding:4px 0}

/* ── Log Expanded Fullscreen Modal (giữ nguyên 1 DOM node -> live 5s + filter + JSON đồng bộ 100%) ── */
#log-modal-bg{position:fixed;inset:0;z-index:175;background:rgba(3,5,10,.78);-webkit-backdrop-filter:blur(6px);backdrop-filter:blur(6px);display:none}
#log-modal-bg.open{display:block}
#card-logs.log-expanded{position:fixed !important;inset:clamp(12px,2vh,26px) clamp(12px,2.5vw,44px) !important;z-index:185 !important;height:auto !important;max-height:none !important;flex:none !important;background:#0b101b;border-color:rgba(var(--accent-rgb),.45);box-shadow:0 24px 72px rgba(0,0,0,.9);padding:12px 15px}
#card-logs.log-expanded .evlist{flex:1 1 0 !important;height:auto !important;max-height:none !important}
#card-logs.log-expanded .ev{padding:6px 10px;font-size:12px}
#card-logs.log-expanded .ev-top{flex-wrap:wrap}
#card-logs.log-expanded .ev .en{max-width:none;white-space:normal}
#card-logs.log-expanded .ev .dt{white-space:normal;overflow-wrap:anywhere;flex:1 1 260px}

/* ── Modals (Chú thích & Cảnh báo đầy đủ) ── */
.modal-bg{position:fixed;inset:0;z-index:185;background:rgba(3,5,10,.78);-webkit-backdrop-filter:blur(6px);backdrop-filter:blur(6px);display:none;align-items:center;justify-content:center;padding:clamp(12px,2vw,24px)}
.modal-bg.open{display:flex}
.modal{width:min(980px,94vw);max-height:88vh;background:#0b101b;border:1px solid var(--bd2);border-radius:var(--r3);box-shadow:0 24px 70px rgba(0,0,0,.85);display:flex;flex-direction:column;overflow:hidden}
.modal-hd{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:11px 15px;border-bottom:1px solid var(--hair);flex:0 0 auto}
.modal-hd h2{margin:0;font-size:15px;display:flex;align-items:center;gap:8px;flex-wrap:wrap}
.modal-bd{padding:13px 15px;overflow-y:auto;flex:1 1 auto;scrollbar-width:thin;scrollbar-color:rgba(255,255,255,.2) transparent}
.help-grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,320px),1fr));gap:10px}
.help-box{background:rgba(255,255,255,.025);border:1px solid var(--hair);border-radius:var(--r1);padding:10px 12px;font-size:12px;color:var(--mut);line-height:1.52}
.help-box strong{display:block;color:var(--txt);margin-bottom:4px;font-size:12.5px}
.help-box ul{margin:4px 0 0 16px;padding:0}
.help-box li{margin:2.5px 0}
.modal-alerts-list{display:flex;flex-direction:column;gap:8px}
.modal-alerts-list .alert{white-space:normal;cursor:default;align-items:flex-start;line-height:1.45}
.modal-alerts-list .alert .atxt{white-space:normal;overflow-wrap:anywhere}

/* ═══ 27" QHD Viewport-Locked Option B (2560×1440 & 2560×1320 — 0px main scroll, giữ #tabs nổi đáy) ═══ */
@media (min-width: 2100px) and (min-height: 1200px){
  html,body{height:100vh;overflow:hidden}
  body{display:flex;flex-direction:column}
  .top{flex:0 0 auto;position:relative;padding:6px 14px;min-height:42px}
  /* padding-bottom: 62px chừa đúng khoảng cho #tabs nổi đáy (bottom:12px + 44px = 56px) + 6px khe thoáng */
  .wrap{max-width:none;width:100%;margin:0;padding:7px 14px var(--tabs-reserve);flex:1 1 0;min-height:0;display:flex;flex-direction:column;overflow:hidden}
  .kpis{flex:0 0 auto;grid-template-columns:repeat(6,minmax(0,1fr))}
  #alerts{flex:0 0 auto}
  .bento{flex:1 1 0;min-height:0;overflow:hidden;gap:8px;margin-top:7px}
  .top-grid{flex:1 1 0;min-height:0;grid-template-columns:repeat(3,minmax(0,1fr));overflow:hidden;gap:10px}
  .bcol{height:100%;overflow:hidden;gap:8px}
  /* Phân bổ chiều cao cân bằng trong từng cột; sublist bên trong được cuộn nội bộ */
  #card-char{flex:0 1 auto;max-height:63%}
  #card-battle{flex:1 1 0}
  #card-quest{flex:1 1 0}
  #card-timer{flex:0 1 auto;max-height:46%}
  #card-market{flex:1 1 0}
  #card-health{flex:0 1 auto;max-height:40%}
  .sublist{max-height:none;flex:1 1 0;min-height:52px}
  .sublist.sub-qclaim{flex:0 1 auto;max-height:34%}
  .sublist.sub-qev{flex:1 1 0;min-height:76px}
  .mkt-split{flex:1 1 0;min-height:0;overflow:hidden;grid-template-columns:repeat(2,minmax(0,1fr));grid-template-rows:minmax(0,1.25fr) minmax(0,0.85fr);gap:6px 8px}
  .mkt-pane{overflow:hidden}
  .mkt-pane.mkt-sold{grid-column:auto}
  .mkt-pane .sublist{flex:1 1 0;min-height:0;max-height:none}
  /* Dải Log ngang ở đáy: 8–10 dòng live (2560×1320 ~9 dòng, 2560×1440 ~10 dòng) */
  #card-logs{flex:0 0 clamp(286px,22.8vh,330px);min-height:0;overflow:hidden}
  #card-logs .evlist{flex:1 1 0;height:auto;min-height:0}
}

/* ═══ Responsive tự động cho các màn nhỏ hơn (không fallback cứng 2 cột ở 1920×1080) ═══ */
/* Ở 1920×1080 (~1890px khả dụng): .top-grid tự xếp 3 cột fluid ~620px + dải log ngang ở đáy */
@media (max-width: 1220px) and (min-width: 821px){
  /* Khi viewport tự gập xuống 2 cột, cột 3 trải ngang 2 thẻ để không tạo khoảng trống mồ côi */
  .bcol:nth-child(3){grid-column:1 / -1;display:grid;grid-template-columns:repeat(2,minmax(0,1fr));align-items:start}
}
@media (max-width: 1100px){
  .top .brand{flex-direction:column;align-items:flex-start;gap:2px;flex:1 1 100%;max-width:100%}
  .top .sub{white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere;width:100%;line-height:1.38}
  .hright{flex-wrap:wrap;margin-left:0;max-width:100%}
  #clock{white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere}
  #tabs{width:max-content;max-width:calc(100vw - 16px)}
  .wrap{padding-bottom:calc(96px + env(safe-area-inset-bottom))}
  .kpis{grid-template-columns:repeat(2,minmax(0,1fr));gap:8px}
  .kpi{padding:8px 11px;gap:3px}
  .kpi .kv-row{flex-direction:column;align-items:flex-start;gap:2px}
  .kpi b{font-size:17px;line-height:1.24;white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere;max-width:100%}
  .kpi small{font-size:12px;line-height:1.36;white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere;max-width:100%}
  #alerts{flex-wrap:wrap;overflow:visible}
  .alert{white-space:normal;overflow:visible;text-overflow:clip;align-items:flex-start;flex:1 1 100%;line-height:1.38}
  .alert .atxt{white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere}
  .log-head{align-items:flex-start}
  .log-bar{justify-content:flex-start}
  .log-bar input[type="search"]{max-width:none}
  .log-hint{display:none}
}
@media (max-width: 820px){
  .top-grid{grid-template-columns:1fr}
}
@media (max-width: 700px){
  body::after{height:52px}
  #tabs{bottom:calc(8px + env(safe-area-inset-bottom));width:max-content;max-width:calc(100vw - 12px);padding:4px;gap:2.5px;border-radius:12px}
  #tabs a,#tabs span{padding:5px 6.5px;font-size:11px;line-height:1.35}
  .top{position:relative;padding:8px 10px;gap:6px 8px}
  .top .brand{flex:1 1 100%;width:100%;max-width:100%;gap:3px}
  .top h1{font-size:14px;white-space:normal;line-height:1.25}
  .top .sub{font-size:12px;line-height:1.38}
  .hright{width:100%;max-width:100%;margin-left:0;flex-wrap:wrap;gap:6px}
  .pill{max-width:100%;white-space:normal;min-height:30px;padding:4px 10px;line-height:1.3}
  button.ghost{min-height:30px;padding:5px 10px;font-size:12px}
  .wrap{padding:8px 10px calc(116px + env(safe-area-inset-bottom))}
  .kpis{grid-template-columns:1fr;gap:6px}
  .kpi{padding:9px 11px;gap:3px}
  .kpi b{font-size:17px}
  .kpi small{font-size:12px}
  .bento{gap:8px;margin-top:8px}
  .top-grid{grid-template-columns:1fr;gap:8px}
  .bcol{gap:8px}
  .card{padding:10px 11px}
  .card h2{white-space:normal;overflow:visible;text-overflow:clip;line-height:1.3}
  .row{flex-wrap:wrap;gap:2px 8px;padding:4px 0;font-size:12.5px}
  .row .rk{white-space:normal;max-width:100%}
  .row b{text-align:left;max-width:100%;flex:0 1 auto;overflow-wrap:anywhere}
  .badge{white-space:normal;max-width:100%;overflow-wrap:anywhere}
  .roster{max-height:220px}
  .charline{padding:6px 8px;gap:4px}
  .charline .ch-n{flex-wrap:wrap;white-space:normal}
  .charline .ch-s{white-space:normal;overflow:visible;text-overflow:clip;text-align:left;flex:1 1 100%;font-size:11.5px;line-height:1.38}
  .stat-grid{grid-template-columns:repeat(3,minmax(0,1fr));gap:5px}
  .mini{padding:5px 4px}
  .mini .ml{white-space:normal;overflow:visible;text-overflow:clip;font-size:11px;line-height:1.25}
  .mini .mv{font-size:14px}
  .mkt-split{grid-template-columns:1fr;gap:8px}
  .mkt-pane.mkt-sold{grid-column:auto}
  .sublist{max-height:230px}
  .srow{flex-wrap:wrap;gap:2px 6px;padding:5px 7px;font-size:12px}
  .srow .sl{white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere;flex:1 1 100%}
  .srow .sr{white-space:normal;text-align:left;flex:0 1 auto}
  .log-card{padding:10px 11px}
  .log-head{flex-direction:column;align-items:stretch;gap:7px}
  .log-title{flex-wrap:wrap}
  .log-bar{width:100%;justify-content:flex-start;gap:5px}
  .lv-pills{width:100%;display:flex;flex-wrap:wrap;gap:4px}
  .lv-btn{flex:1 1 auto;text-align:center;min-height:30px;padding:5px 7px}
  .log-bar select,.log-bar input[type="search"]{min-height:34px;font-size:12.5px;min-width:0}
  #log-ev{flex:1 1 100%;max-width:100%}
  .log-bar input[type="search"]{flex:1 1 100%;max-width:100%}
  #log-limit{flex:0 1 auto;max-width:100%}
  .log-bar .btn-sm{min-height:32px;padding:5px 10px}
  .evlist{height:clamp(320px,46vh,440px)}
  .ev{padding:6px 8px;font-size:12px}
  .ev-top{flex-wrap:wrap;gap:4px 6px;align-items:center}
  .ev .en{max-width:100%;white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere}
  .ev .dt{white-space:normal;overflow:visible;text-overflow:clip;overflow-wrap:anywhere;flex:1 1 100%}
  .ev .raw-btn{min-height:24px;padding:2px 8px}
  .log-foot{flex-direction:column;align-items:stretch;gap:6px}
  .log-foot-r{width:100%;justify-content:flex-start}
  .log-foot-r .btn-sm{min-height:30px;padding:5px 10px}
  #card-logs.log-expanded{inset:0 !important;border-radius:0 !important;border:0 !important;padding:10px 10px calc(10px + env(safe-area-inset-bottom)) !important;overscroll-behavior:contain}
  #card-logs.log-expanded .log-head{max-height:42vh;overflow-y:auto}
  .modal-bg{padding:8px}
  .modal{width:100% !important;max-width:100%;max-height:92vh;border-radius:var(--r2)}
  .modal-hd{padding:10px 12px;flex-wrap:wrap}
  .modal-hd h2{font-size:14px}
  .modal-bd{padding:10px 12px}
  .help-grid{grid-template-columns:1fr}
}
</style></head><body>
<div id="tabs"><span class="on">🎮 DawnGlass</span></div>
<header class="top">
  <div class="brand"><h1>🎮 DAWNGLASS — LIVE STATUS</h1><div class="sub" id="summary">đang tải…</div></div>
  <div class="hright">
    <span class="pill" id="live" role="status"><i class="led"></i><span id="clock">đang tải…</span></span>
    <button type="button" class="ghost" id="btn-help" aria-haspopup="dialog" aria-controls="modal-help" title="Xem chú thích và nguồn dữ liệu">ℹ️ Chú thích</button>
    <button type="button" class="ghost" id="refresh" aria-label="Làm mới dữ liệu"><span class="ic">↻</span> Làm mới</button>
  </div>
</header>

<main class="wrap">
  <div class="kpis" id="kpis">
    <div class="kpi">
      <div class="lb"><span>Level / XP</span><button type="button" class="info-btn" data-tip="Cấp độ hiện tại và kinh nghiệm tích lũy của nhân vật đang hoạt động. Cập nhật cuối mỗi cycle bot." data-src="bot_state.json" aria-label="Chú thích Level và XP">ⓘ</button></div>
      <div class="kv-row"><b id="k-level">—</b><small id="k-xp">—</small></div>
    </div>
    <div class="kpi">
      <div class="lb"><span>Gold (Pocket)</span><button type="button" class="info-btn" data-tip="Vàng mang trong túi nhân vật, CHƯA bao gồm vàng gửi trong Bank. Bot có thể gửi Bank khi về thị trấn." data-src="bot_state.json" aria-label="Chú thích Gold">ⓘ</button></div>
      <div class="kv-row"><b id="k-gold">—</b><small id="k-gold-sub">pocket · chưa gồm Bank</small></div>
    </div>
    <div class="kpi">
      <div class="lb"><span>HP</span><button type="button" class="info-btn" data-tip="Máu hiện tại / máu tối đa (và %). Dưới 40% thanh chuyển cam/đỏ; bot tự về Fountain hồi máu khi thấp." data-src="bot_state.json" aria-label="Chú thích HP">ⓘ</button></div>
      <div class="kv-row"><b id="k-hp">—</b><small id="k-hp-sub">—</small></div>
      <div class="hp-wrap"><i class="bar" id="k-hpbar"><i></i></i></div>
    </div>
    <div class="kpi">
      <div class="lb"><span>Energy</span><button type="button" class="info-btn" data-tip="Năng lượng đánh quái. Nếu về 0 thì không thể mở trận đánh mới; thua trận thường bị trừ 50–100 Energy." data-src="bot_state.json" aria-label="Chú thích Energy">ⓘ</button></div>
      <div class="kv-row"><b id="k-energy">—</b><small>0 = hết lượt · thua -50..100</small></div>
    </div>
    <div class="kpi">
      <div class="lb"><span>Map hiện tại</span><button type="button" class="info-btn" data-tip="Bản đồ gần nhất bot đứng trong game kèm tên, ID ngắn và class nhân vật." data-src="bot_state.json" aria-label="Chú thích Map">ⓘ</button></div>
      <div class="kv-row"><b id="k-map">—</b><small id="k-char">—</small></div>
    </div>
    <div class="kpi">
      <div class="lb"><span>Thắng / Thua</span><button type="button" class="info-btn" data-tip="Thắng / thua tích lũy của nhân vật ĐANG CHƠI (MAIN hoặc ALT), tỉ lệ thắng và chuỗi thua liên tiếp. Từng nhân vật có số riêng trong thẻ Nhân vật." data-src="bot_state.json + characters/*.json" aria-label="Chú thích Thắng Thua">ⓘ</button></div>
      <div class="kv-row"><b id="k-wl">—</b><small id="k-other">—</small></div>
    </div>
  </div>

  <div id="alerts" aria-live="polite"></div>

  <div class="bento">
    <div class="top-grid">
      <div class="bcol" data-col="1">
        <section class="card" id="card-char">
          <div class="card-hd">
            <h2>🧙 Nhân vật &amp; trạng thái</h2>
            <button type="button" class="info-btn" data-tip="Chi tiết nhân vật đang chạy: chỉ số, nghề (professions), thống kê hoạt động, chế độ Smithy, cooldown và lỗi gần nhất." data-src="bot_state.json + characters/*.json" aria-label="Chú thích thẻ Nhân vật">ⓘ</button>
          </div>
          <div class="card-body scroll-y" id="character"><div class="empty">đang tải…</div></div>
        </section>

        <section class="card" id="card-battle">
          <div class="card-hd">
            <h2>⚔️ Battle &amp; Blacklist</h2>
            <button type="button" class="info-btn" data-tip="Trận đang đánh (nếu có), kết quả trận gần nhất, chuỗi thua liên tiếp, guard và danh sách encounter đang bị blacklist để tránh thua lặp." data-src="bot_events.jsonl + bot_state.json" aria-label="Chú thích thẻ Battle">ⓘ</button>
          </div>
          <div class="card-body" id="battle"><div class="empty">đang tải…</div></div>
        </section>
      </div>

      <div class="bcol" data-col="2">
        <section class="card" id="card-quest">
          <div class="card-hd">
            <h2>📜 Quest &amp; kế hoạch</h2>
            <button type="button" class="info-btn" data-tip="Quest đang theo dõi, kế hoạch cycle gần nhất (plan_kind, quái/map mục tiêu, lý do) cùng lịch sử nhận, thu thập và nộp quest." data-src="bot_state.json + bot_events.jsonl" aria-label="Chú thích thẻ Quest">ⓘ</button>
          </div>
          <div class="card-body" id="quest"><div class="empty">đang tải…</div></div>
        </section>

        <section class="card" id="card-timer">
          <div class="card-hd">
            <h2>⏱ Timer &amp; Session</h2>
            <button type="button" class="info-btn" data-tip="Nhịp hoạt động liên tục trong khung 07:10–02:10 VN (phiên 20–40m ↔ break 5–15m, hết break tự vào phiên kế ngay), nghỉ 02:10–07:10 VN. Systemd timer đóng vai trò starter + watchdog khôi phục khi process dừng." data-src="systemctl --user + scheduler_state.json + account_state.json" aria-label="Chú thích thẻ Timer">ⓘ</button>
          </div>
          <div class="card-body scroll-y" id="timer"><div class="empty">đang tải…</div></div>
        </section>
      </div>

      <div class="bcol" data-col="3">
        <section class="card" id="card-market">
          <div class="card-hd">
            <h2>🏪 Market &amp; Craft</h2>
            <button type="button" class="info-btn" data-tip="Các đơn đang niêm yết trên chợ, lịch sử đã bán thành công, tổng doanh thu/phí, thống kê craft arbitrage, cooldown bỏ qua craft và cache giá gần nhất." data-src="market_state.json + market_events" aria-label="Chú thích thẻ Market">ⓘ</button>
          </div>
          <div class="card-body" id="market"><div class="empty">đang tải…</div></div>
        </section>

        <section class="card" id="card-health">
          <div class="card-hd">
            <h2>🩺 State &amp; Sức khỏe hệ thống</h2>
            <button type="button" class="info-btn" data-tip="Độ mới của các file state cục bộ, phân bố log INFO/WARN/ERROR, top event 6h gần nhất và cảnh báo vòng lặp/lỗi." data-src="state/*.json + bot_events.jsonl" aria-label="Chú thích thẻ Sức khỏe">ⓘ</button>
          </div>
          <div class="card-body scroll-y" id="health"><div class="empty">đang tải…</div></div>
        </section>
      </div>
    </div>

    <div id="log-modal-bg" aria-hidden="true"></div>
    <section class="card log-card" id="card-logs">
      <div class="log-head">
        <div class="log-title">
          <h2>📋 Lịch sử hành động (Live Log)</h2>
          <span class="badge ok" id="log-auto">🔄 5s</span>
          <button type="button" class="info-btn" data-tip="Hiển thị toàn bộ sự kiện trong bot_events.jsonl (không lọc bỏ battle_cmd hay cycle_plan). Event mới tự động chèn lên đầu mỗi 5s, giữ nguyên bộ lọc và vị trí cuộn hiện tại. Bấm Mở rộng để xem rộng và đọc raw JSON." data-src="/api/board/logs → bot_events.jsonl" aria-label="Chú thích Lịch sử hành động">ⓘ</button>
        </div>
        <div class="log-bar">
          <div class="lv-pills" id="lv-pills" role="group" aria-label="Lọc theo mức log">
            <button type="button" class="lv-btn on" data-lv="">Tất cả</button>
            <button type="button" class="lv-btn lv-INFO" data-lv="INFO">INFO</button>
            <button type="button" class="lv-btn lv-WARN" data-lv="WARN">WARN</button>
            <button type="button" class="lv-btn lv-ERROR" data-lv="ERROR">ERROR</button>
          </div>
          <select id="log-ev" aria-label="Lọc theo loại event"><option value="">Tất cả loại event</option></select>
          <input type="search" id="log-q" placeholder="Tìm event, chi tiết, JSON…" autocomplete="off">
          <select id="log-limit" aria-label="Số dòng mỗi lần tải">
            <option value="100">100/tr</option>
            <option value="200" selected>200/tr</option>
            <option value="500">500/tr</option>
          </select>
          <button type="button" class="btn-sm" id="log-reload" title="Làm mới log">↻</button>
          <button type="button" class="btn-sm" id="log-reset" title="Xóa lọc">✕</button>
          <button type="button" class="btn-sm pri" id="log-expand" aria-expanded="false" title="Mở rộng toàn màn hình xem log &amp; raw JSON">⛶ Mở rộng</button>
        </div>
      </div>

      <div class="evlist" id="actions"><div class="empty" style="padding:10px">đang tải…</div></div>

      <div class="log-foot">
        <div class="log-foot-l">
          <span id="log-count">đang tải log…</span>
          <span class="log-hint muted">· Mới nhất ở trên · tự động 5s · bấm <b>JSON</b> xem raw (đã ẩn dữ liệu nhạy cảm)</span>
        </div>
        <div class="log-foot-r">
          <button type="button" class="btn-sm pri" id="log-more" disabled>Tải thêm</button>
          <button type="button" class="btn-sm" id="log-all" disabled>Tải tất cả</button>
          <button type="button" class="btn-sm" id="log-top">↑ Đầu</button>
        </div>
      </div>
    </section>
  </div>
</main>

<!-- Modal: Chú thích & nguồn dữ liệu (mở từ nút header, không chiếm diện tích màn chính) -->
<div class="modal-bg" id="modal-help" role="dialog" aria-modal="true" aria-labelledby="modal-help-title" aria-hidden="true">
  <div class="modal">
    <div class="modal-hd">
      <h2 id="modal-help-title">ℹ️ Chú thích &amp; nguồn dữ liệu <span class="badge info">Read-only · Poll 5s</span></h2>
      <button type="button" class="btn-sm" data-close-modal="modal-help">✕ Đóng (Esc)</button>
    </div>
    <div class="modal-bd">
      <div class="help-grid">
        <div class="help-box">
          <strong>Cơ chế cập nhật &amp; nhịp chạy</strong>
          Trang này chỉ đọc (read-only) các file cục bộ và gọi <code>/api/board</code> mỗi 5 giây. Bot DawnGlass chạy vòng lặp liên tục trong khung <b>07:10–02:10 VN</b> (phiên 20–40m → break 5–15m → hết break tự vào phiên kế ngay, khớp <code>Break đến</code>) và dừng sạch ở <b>02:10–07:10 VN</b>. Systemd timer đóng vai trò <b>starter + watchdog</b> (mở ngày lúc 07:10 và tự khôi phục nếu process dừng giữa khung).
        </div>
        <div class="help-box">
          <strong>Nguồn dữ liệu</strong>
          <ul>
            <li><code>bot_state.json</code> &amp; <code>characters/*.json</code>: cấp độ, XP, Gold, HP, Energy, Map, nghề, cooldown, blacklist.</li>
            <li><code>scheduler_state.json</code> &amp; <code>account_state.json</code>: phiên hiện tại, thời gian nghỉ (break), số phiên theo ngày.</li>
            <li><code>market_state.json</code>: listing chợ, lịch sử đã bán thành công (<code>sales_history</code>), doanh thu/phí, craft arbitrage, cache giá.</li>
            <li><code>bot_events.jsonl</code>: toàn bộ lịch sử sự kiện bot (phân trang qua <code>/api/board/logs</code>).</li>
            <li><code>systemctl --user</code>: trạng thái timer &amp; service <code>dawnglass-bot</code>.</li>
          </ul>
        </div>
        <div class="help-box">
          <strong>Giải thích thuật ngữ chính</strong>
          <ul>
            <li><b>Gold (Pocket)</b>: vàng trong túi nhân vật, chưa tính vàng gửi Bank.</li>
            <li><b>Energy</b>: về 0 không mở được battle; thua trận thường tốn 50–100.</li>
            <li><b>consecutive_losses</b>: số trận thua liên tiếp; đạt ngưỡng thì guard sẽ hồi máu hoặc đưa encounter vào blacklist.</li>
            <li><b>Blacklist (id: / sig:)</b>: encounter cụ thể hoặc chữ ký quái+map bị bỏ qua tạm thời tới mốc hết hạn để tránh thua lặp.</li>
            <li><b>smithy_mode / break_until</b>: chế độ rèn hiện tại và mốc nghỉ tự nhiên giữa các phiên.</li>
          </ul>
        </div>
        <div class="help-box">
          <strong>Bảo mật &amp; trải nghiệm xem log</strong>
          <ul>
            <li>Không đọc/hiển thị email, địa chỉ ví đầy đủ, đường dẫn file session hay thông tin xác thực.</li>
            <li>Poll 5s tự động chèn event mới lên đầu danh sách log, giữ nguyên bộ lọc và vị trí cuộn đang xem (nếu đang cuộn xuống thì không bị giật).</li>
            <li>Bấm <b>⛶ Mở rộng</b> trên dải Log để xem full-screen, đọc chi tiết dài và mở raw JSON rộng rãi; bấm <b>Esc</b> để đóng.</li>
            <li>Chạm trực tiếp vào biểu tượng <b>ⓘ</b> cạnh mỗi mục để mở chú thích; chạm ra ngoài hoặc <b>Esc</b> để đóng.</li>
          </ul>
        </div>
      </div>
    </div>
  </div>
</div>

<!-- Modal: Danh sách đầy đủ cảnh báo -->
<div class="modal-bg" id="modal-alerts" role="dialog" aria-modal="true" aria-labelledby="modal-alerts-title" aria-hidden="true">
  <div class="modal" style="width:min(760px,92vw)">
    <div class="modal-hd">
      <h2 id="modal-alerts-title">⚠️ Toàn bộ cảnh báo hiện tại</h2>
      <button type="button" class="btn-sm" data-close-modal="modal-alerts">✕ Đóng (Esc)</button>
    </div>
    <div class="modal-bd">
      <div class="modal-alerts-list" id="modal-alerts-body"></div>
    </div>
  </div>
</div>

<div id="tip-pop" role="tooltip" aria-hidden="true"></div>

<script>
const $=id=>document.getElementById(id);
const esc=s=>String(s==null?'':s).replace(/[&<>"]/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
const attr=s=>esc(String(s==null?'':s));
const scrollPath=(root,n)=>{const p=[];let c=n;while(c&&c!==root){let i=0,s=c;while((s=s.previousElementSibling))i++;p.unshift(c.tagName+'.'+String(c.className||'')+':'+i);c=c.parentElement;}return p.join('/');};
const scrollSnapshot=(root)=>{const m={};if(!root)return m;for(const n of root.querySelectorAll('*')){const cs=getComputedStyle(n);if(!(/(auto|scroll)/.test(cs.overflowY)||/(auto|scroll)/.test(cs.overflowX)))continue;if(n.scrollTop||n.scrollLeft)m[scrollPath(root,n)]=[n.scrollTop,n.scrollLeft];}return m;};
const scrollRestore=(root,m)=>{if(!root||!m)return;for(const n of root.querySelectorAll('*')){const v=m[scrollPath(root,n)];if(v&&(n.scrollTop!==v[0]||n.scrollLeft!==v[1])){n.scrollTop=v[0];n.scrollLeft=v[1];}}};
const put=(el,h)=>{if(el&&el._h!==h){const rt=el.scrollTop,rl=el.scrollLeft,sm=scrollSnapshot(el);el._h=h;el.innerHTML=h;if(rt||rl){el.scrollTop=rt;el.scrollLeft=rl;}scrollRestore(el,sm);}};
const num=v=>v==null?'—':Number(v).toLocaleString('vi-VN');
const fmtP=v=>{if(v==null||v==='')return '—';const n=Number(v);if(isNaN(n))return String(v);return Number.isInteger(n)?String(n):n.toFixed(1);};
const THIS_YEAR=new Date().getFullYear();

const tsFmt=(s)=>{
  if(!s)return '—';
  const d=new Date(Number(s)*1000);
  if(isNaN(d))return '—';
  const p=n=>String(n).padStart(2,'0');
  const yr=d.getFullYear()!==THIS_YEAR?'/'+d.getFullYear():'';
  return p(d.getDate())+'/'+p(d.getMonth()+1)+yr+' '+p(d.getHours())+':'+p(d.getMinutes())+':'+p(d.getSeconds());
};
const tsShort=(s)=>{
  if(!s)return '—';
  const d=new Date(Number(s)*1000);
  if(isNaN(d))return '—';
  const p=n=>String(n).padStart(2,'0');
  return p(d.getHours())+':'+p(d.getMinutes())+':'+p(d.getSeconds());
};
const dur=(sec)=>{
  sec=Math.max(0,Math.round(Number(sec)||0));
  if(sec<60)return sec+'s';
  if(sec<3600)return Math.floor(sec/60)+'m'+String(sec%60).padStart(2,'0')+'s';
  const h=Math.floor(sec/3600),m=Math.floor((sec%3600)/60);
  return h+'h'+String(m).padStart(2,'0')+'m';
};
const relTime=(ts,nowSec)=>{
  if(!ts)return '';
  const diff=Math.round((Number(nowSec||Date.now()/1000))-Number(ts));
  if(Math.abs(diff)<5)return 'vừa xong';
  return diff>0?(dur(diff)+' trước'):('sau '+dur(-diff));
};
const tipBtn=(tip,src='')=>`<button type="button" class="info-btn" data-tip="${attr(tip)}"${src?` data-src="${attr(src)}"`:''} aria-label="Chú thích">ⓘ</button>`;
const rowHtml=(label,valHtml,tip='',src='')=>`<div class="row"><span class="rk">${esc(label)}${tip?tipBtn(tip,src):''}</span><b>${valHtml}</b></div>`;

/* ── Modals (Chú thích, Cảnh báo đầy đủ, Log Mở rộng) ── */
function openModal(id){
  const el=$(id);
  if(!el)return;
  el.classList.add('open');
  el.setAttribute('aria-hidden','false');
}
function closeModal(id){
  const el=$(id);
  if(!el)return;
  el.classList.remove('open');
  el.setAttribute('aria-hidden','true');
}
function setLogExpanded(on){
  const card=$('card-logs'), bg=$('log-modal-bg'), btn=$('log-expand');
  if(!card||!bg||!btn)return;
  card.classList.toggle('log-expanded',!!on);
  bg.classList.toggle('open',!!on);
  bg.setAttribute('aria-hidden',on?'false':'true');
  btn.setAttribute('aria-expanded',on?'true':'false');
  btn.textContent=on?'✕ Thu gọn':'⛶ Mở rộng';
  btn.title=on?'Thu gọn về dải log đáy (Esc)':'Mở rộng toàn màn hình xem log & raw JSON';
}

$('btn-help').addEventListener('click',()=>openModal('modal-help'));
$('log-expand').addEventListener('click',()=>{
  setLogExpanded(!$('card-logs').classList.contains('log-expanded'));
});
$('log-modal-bg').addEventListener('click',()=>setLogExpanded(false));
document.querySelectorAll('[data-close-modal]').forEach(b=>{
  b.addEventListener('click',()=>closeModal(b.getAttribute('data-close-modal')));
});
document.querySelectorAll('.modal-bg').forEach(bg=>{
  bg.addEventListener('click',e=>{if(e.target===bg) closeModal(bg.id);});
});

/* ── Accessible + mobile-friendly tooltip popover ── */
const tipPop=$('tip-pop');
let activeTipBtn=null;
function hideTip(){
  if(activeTipBtn){activeTipBtn.setAttribute('aria-expanded','false');activeTipBtn=null;}
  tipPop.classList.remove('show');
  tipPop.setAttribute('aria-hidden','true');
}
function showTip(btn){
  const text=btn.getAttribute('data-tip');
  if(!text)return;
  const src=btn.getAttribute('data-src')||'';
  if(activeTipBtn && activeTipBtn!==btn) activeTipBtn.setAttribute('aria-expanded','false');
  activeTipBtn=btn;
  btn.setAttribute('aria-expanded','true');
  tipPop.innerHTML=esc(text)+(src?`<span class="tip-src">Nguồn: ${esc(src)}</span>`:'');
  tipPop.classList.add('show');
  tipPop.setAttribute('aria-hidden','false');
  const r=btn.getBoundingClientRect();
  const pw=tipPop.offsetWidth||260, ph=tipPop.offsetHeight||64;
  let left=r.left+r.width/2-pw/2;
  left=Math.max(12,Math.min(window.innerWidth-pw-12,left));
  let top=r.bottom+8;
  if(top+ph>window.innerHeight-16) top=Math.max(12,r.top-ph-8);
  tipPop.style.left=left+'px';
  tipPop.style.top=top+'px';
}
document.addEventListener('click',e=>{
  const btn=e.target.closest('.info-btn');
  if(btn){
    e.preventDefault();e.stopPropagation();
    if(activeTipBtn===btn) hideTip(); else showTip(btn);
    return;
  }
  if(!e.target.closest('#tip-pop')) hideTip();
});
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'){
    if(activeTipBtn){hideTip();return;}
    if($('card-logs').classList.contains('log-expanded')){setLogExpanded(false);return;}
    closeModal('modal-help');
    closeModal('modal-alerts');
  }
});
if(window.matchMedia && window.matchMedia('(hover: hover)').matches){
  document.addEventListener('mouseover',e=>{const b=e.target.closest('.info-btn');if(b) showTip(b);});
  document.addEventListener('mouseout',e=>{const b=e.target.closest('.info-btn');if(b && !b.contains(e.relatedTarget) && e.relatedTarget!==tipPop) hideTip();});
}
document.addEventListener('scroll',()=>{if(activeTipBtn) hideTip();},{capture:true,passive:true});

/* ── Main dashboard render (called every 5s) ── */
let lastData=null;
function render(d){
  lastData=d;
  const now=d.now||Date.now()/1000;
  const b=d.bot||{};
  const bl=d.blacklist||{};
  const bt=d.battle||{};
  const hl=d.health||{};

  const roleTag=(b.role==='alt')?'ALT':'MAIN';
  $('summary').textContent=
    '['+roleTag+'] '+(b.name||'?')+' · '+(b.id||'—')+(b.class_id?' ('+b.class_id+')':'')+
    ' · Lv'+(b.level??'—')+' · '+num(b.gold)+'g · '+(b.map_id||'—')+
    (b.state_age_s!=null?' · state '+dur(b.state_age_s)+' trước':'');
  const liveEl=$('live');
  liveEl.className='pill ok';
  $('clock').textContent='LIVE · poll '+tsShort(now);

  // KPIs
  $('k-level').textContent='Lv '+(b.level??'—');
  $('k-xp').textContent='XP '+num(b.xp)+' · Q '+num(b.quests_completed)+' · craft '+num(b.crafts);
  $('k-gold').textContent=num(b.gold)+' g';
  $('k-gold-sub').textContent=b.bank_gold!=null?('pocket · Bank '+num(b.bank_gold)+'g'):'pocket · chưa gồm Bank';
  $('k-hp').textContent=(b.hp??'—')+' / '+(b.max_hp??'—')+(b.hp_pct!=null?' ('+b.hp_pct+'%)':'');
  const hpPct=b.hp_pct!=null?Number(b.hp_pct):0;
  const bar=$('k-hpbar');
  bar.className='bar'+(hpPct<40?' low':'');
  bar.firstElementChild.style.width=Math.max(0,Math.min(100,hpPct)).toFixed(1)+'%';
  $('k-hp-sub').textContent=hpPct<40?'HP thấp — cần Fountain':'HP ổn định';
  $('k-energy').textContent=num(b.energy);
  $('k-map').textContent=b.map_id||'—';
  $('k-char').textContent=roleTag+' · '+(b.name||'—')+(b.id?' · '+b.id:'')+(b.class_id?' · '+b.class_id:'');
  $('k-wl').textContent=num(b.battles_won)+' / '+num(b.battles_lost);
  $('k-other').textContent=(b.win_rate!=null?('WR '+b.win_rate+'% · '):'')+'thua liên tiếp '+(b.consecutive_losses??0)+' · '+roleTag;

  // Alerts (ribbon gọn + modal xem đủ)
  const al=d.alerts||[];
  const maxInline=2;
  const alItemsHtml=al.map(a=>{
    const cls=a.level==='bad'?'bad':(a.level==='info'?'info':'');
    const ic=a.level==='bad'?'⛔':(a.level==='info'?'ℹ️':'⚠️');
    return `<div class="alert ${cls}" title="${attr(a.text)}"><span>${ic}</span><span class="atxt">${esc(a.text)}</span></div>`;
  });
  let alBarHtml='';
  if(al.length){
    alBarHtml=alItemsHtml.slice(0,maxInline).join('');
    if(al.length>maxInline){
      alBarHtml+=`<button type="button" class="alert-more" id="btn-alerts-more">+${al.length-maxInline} cảnh báo</button>`;
    }
  }
  put($('alerts'),alBarHtml);
  put($('modal-alerts-body'),al.length?alItemsHtml.join(''):'<div class="empty">Không có cảnh báo nào.</div>');
  $('modal-alerts-title').textContent=`⚠️ Toàn bộ cảnh báo hiện tại (${al.length})`;

  // Card 1: Character
  let h='';
  const roleBadge=(b.role==='alt')?'<span class="badge warn">ALT — đang chơi</span>':'<span class="badge ok">MAIN — đang chơi</span>';
  h+=rowHtml('Đang chơi',`${roleBadge} <b>${esc(b.name||'—')}</b> <span class="badge mono">${esc(b.id||'—')}</span>${b.class_id?`<span class="badge info">${esc(b.class_id)}</span>`:''}`,'Nhân vật bot đang điều khiển trong session hiện tại (MAIN hoặc ALT theo account_state.json). Số liệu bên dưới thuộc riêng nhân vật này.','bot_state.json + characters/*.json + account_state.json');
  const roster=d.characters||[];
  if(roster.length){
    h+=`<h3>Danh sách nhân vật (${roster.length}) ${tipBtn('Danh sách toàn bộ nhân vật trong tài khoản: MAIN và ALT. Bot luân phiên session giữa các nhân vật; khung KPI phía trên chỉ hiển thị nhân vật đang chơi, còn từng dòng ở đây là state lưu riêng của mỗi nhân vật (có thể cũ hơn nếu nhân vật đó không chạy session gần đây).','account_state.json + characters/*.json')}</h3>`;
    const cl=roster.map(c=>{
      const rb=c.role==='alt'?'<span class="badge warn">ALT</span>':'<span class="badge ok">MAIN</span>';
      const act=c.active?'<span class="badge info">đang chơi</span>':'';
      const age=c.state_age_s!=null?` · ${dur(c.state_age_s)} trước`:'';
      const detailTxt=`Lv${c.level??'—'} · XP ${num(c.xp)} · ${num(c.gold)}g · HP ${c.hp??'—'}/${c.max_hp??'—'} · EN ${num(c.energy)} · ${c.map_id||'—'} · ${num(c.battles_won)}W/${num(c.battles_lost)}L · Q${num(c.quests_completed)}${age}`;
      return `<div class="charline${c.active?' active-ch':''}"><div class="ch-n">${rb}<b>${esc(c.name||'—')}</b> <span class="mono muted">${esc(c.id||'')}</span>${act}</div>`+
        `<div class="ch-s" title="${attr(detailTxt)}">Lv${esc(c.level??'—')} · ${num(c.gold)}g · HP ${esc(c.hp??'—')}/${esc(c.max_hp??'—')} · EN ${num(c.energy)} · <span class="mono">${esc(c.map_id||'—')}</span> · ${num(c.battles_won)}W/${num(c.battles_lost)}L · Q${num(c.quests_completed)}${age?` <span class="muted">(${dur(c.state_age_s)})</span>`:''}</div></div>`;
    }).join('');
    h+=`<div class="roster">${cl}</div>`;
  }
  h+=rowHtml('Xác thực',`<span class="badge ok">${esc(b.auth_mode||'—')}</span><span class="badge">${esc(b.registration_status||'—')}</span>`,'Chế độ đăng nhập ví/tài khoản (ẩn địa chỉ ví và file session).','bot_state.json');
  h+=rowHtml('HP / Energy / Map',`${esc(b.hp??'—')}/${esc(b.max_hp??'—')} (${b.hp_pct??'—'}%) · EN ${num(b.energy)} · <span class="mono">${esc(b.map_id||'—')}</span>`,'Tình trạng sinh lực, năng lượng và vị trí map cuối cùng được ghi nhận.','bot_state.json');
  h+=rowHtml('Quest theo dõi',`<span class="mono">${esc(b.tracked_quest||'—')}</span>`,'Quest bot đang ưu tiên theo dõi trong state hiện tại.','bot_state.json');
  h+=rowHtml('Smithy / Thị trấn',`<span class="badge">${esc(b.smithy_mode||'—')}</span>${b.smithy_cooldown_rem_s>0?' · CD còn '+dur(b.smithy_cooldown_rem_s):' · CD sẵn sàng'}${b.last_town_trip_at?' · về town '+tsShort(b.last_town_trip_at):''}`,'Chế độ rèn (smithy_mode), cooldown smithy và lần về thị trấn gần nhất.','bot_state.json');
  const dcds=b.dungeon_cooldowns||[];
  h+=rowHtml('Dungeon',`rooms ${num(b.dungeon_rooms_cleared)} · xong ${num(b.dungeon_runs_completed)} · thua ${num(b.dungeon_runs_failed)}${dcds.length?' · '+dcds.length+' CD':''}${b.dungeon_last_gate_reason?' · '+esc(b.dungeon_last_gate_reason):''}`,'Thống kê dungeon, số phòng đã vượt, cooldown dungeon và lý do gate gần nhất (nếu có).','bot_state.json');
  h+=rowHtml('Lỗi / Thua liên tiếp',`<span class="badge ${(b.consecutive_errors||0)?'bad':'ok'}">err=${b.consecutive_errors??0}</span><span class="badge ${(b.consecutive_losses||0)>=2?'warn':((b.consecutive_losses||0)?'info':'ok')}">losses=${b.consecutive_losses??0}</span>`,'Số lỗi liên tiếp và số trận thua liên tiếp hiện tại. Guard tự kích hoạt khi vượt ngưỡng.','bot_state.json');
  h+=rowHtml('State cập nhật',`${tsFmt(b.updated_at)} <span class="muted">(${relTime(b.updated_at,now)})</span>`,'Mốc thời gian bot ghi state gần nhất. Dữ liệu chỉ đổi khi bot chạy cycle mới.','bot_state.json');
  h+=`<h3>Thống kê tích lũy · ${esc(b.name||'đang chơi')} (${roleTag}) ${tipBtn('Các bộ đếm tích lũy của RIÊNG nhân vật đang chơi trong bot_state.json & character state (không cộng gộp main/alt).','bot_state.json + characters/*.json')}</h3>`;
  h+=`<div class="stat-grid">
    <div class="mini"><div class="ml">Quest xong</div><div class="mv">${num(b.quests_completed)}</div></div>
    <div class="mini"><div class="ml">Craft</div><div class="mv">${num(b.crafts)}</div></div>
    <div class="mini"><div class="ml">Gather</div><div class="mv">${num(b.gathers)}</div></div>
    <div class="mini"><div class="ml">Achievement</div><div class="mv">${num(b.achievements)}</div></div>
    <div class="mini"><div class="ml">Tách đồ</div><div class="mv">${num(b.items_dismantled)}</div></div>
    <div class="mini"><div class="ml">Dust thu được</div><div class="mv">${num(b.total_dust_dismantled)}</div></div>
  </div>`;
  const profs=Object.entries(b.professions||{});
  h+=`<h3>Nghề (Professions) ${tipBtn('Cấp độ các nghề thu thập/chế tạo của nhân vật.','bot_state.json')}</h3>`;
  h+=profs.length?`<div class="chips">${profs.map(([k,v])=>`<span class="badge info">${esc(k)} <b>Lv${esc(v)}</b></span>`).join('')}</div>`:`<div class="empty">Chưa có dữ liệu nghề.</div>`;
  if(b.attributes && b.attributes.attributes){
    const at=b.attributes;
    const parts=Object.entries(at.attributes).filter(([,v])=>v).map(([k,v])=>`${k} ${v}`);
    h+=`<h3>Thuộc tính (Build: ${esc(at.element||'?')}) ${tipBtn('Lần cộng điểm thuộc tính gần nhất ghi trong log attributes_updated.','bot_events.jsonl')}</h3>`;
    h+=`<div class="chips">${parts.map(x=>`<span class="badge">${esc(x)}</span>`).join('')}<span class="muted" style="font-size:11px;align-self:center">${tsFmt(at.at)}</span></div>`;
  }
  if(b.last_error){
    const errActive=(typeof b.last_error_active==='boolean')?b.last_error_active:((b.consecutive_errors||0)>0);
    if(errActive){
      const errAt=b.last_error_at?` <span class="muted">(${tsFmt(b.last_error_at)})</span>`:'';
      h+=`<div class="errbox"><b>last_error:</b> ${esc(b.last_error)}${errAt}</div>`;
    }else{
      const staleAt=b.last_error_at||b.updated_at;
      const staleTs=staleAt?` · ${tsFmt(staleAt)}`:'';
      h+=`<div class="errbox stale"><span class="badge ok">đã khắc phục</span> <span class="muted">Lỗi cũ đã khắc phục (last_error cũ: ${esc(b.last_error)}${staleTs})</span></div>`;
    }
  }else if(b.last_error_cleared_at){
    h+=rowHtml('Lỗi gần nhất',`<span class="badge ok">đã khắc phục</span> <span class="muted">xóa lúc ${tsFmt(b.last_error_cleared_at)}</span>`,'Lỗi trước đó đã tự động xóa sau khi cycle chạy thành công hoặc normalize state.','bot_state.json');
  }
  put($('character'),h);

  // Card 2: Battle & Blacklist
  h='';
  if(bt.active){
    h+=rowHtml('Trận đang đánh',`<span class="badge warn">ACTIVE</span> ${esc(bt.active.encounter_type||'?')} ×${esc(bt.active.group_size??'?')}${bt.active.char_name?' · '+esc(bt.active.char_name):''}`,'Phát hiện battle_started mới hơn cả battle_completed/battle_aborted gần nhất trong vòng 1h.','bot_events.jsonl');
    h+=rowHtml('Encounter active',`<span class="mono">${esc(bt.active.encounter_id||'—')}</span> · từ ${tsFmt(bt.active.at)} (${dur(bt.active.elapsed_s)})`);
  }else{
    h+=rowHtml('Trận đang đánh',`<span class="badge ok">Không có</span>`,'Không có trận nào đang diễn ra theo log gần nhất (đã tính cả battle_aborted).','bot_events.jsonl');
  }
  if(bt.last){
    const w=bt.last.winner;
    const aborted=!!bt.last.aborted;
    const cls=w==='player'?'ok':(w==='enemy'?'bad':'warn');
    const lbl=aborted?('HỦY'+(bt.last.reason?': '+esc(bt.last.reason):'')):(w==='player'?'THẮNG':(w==='enemy'?'THUA':esc(w||'?')));
    h+=rowHtml('Trận gần nhất',`<span class="badge ${cls}">${lbl}</span> ${esc(bt.last.turns??'?')} lượt${bt.last.char_name?' · '+esc(bt.last.char_name):''} · ${tsFmt(bt.last.at)}`,aborted?'Trận gần nhất kết thúc bằng battle_aborted (vd turn_limit) — không tính thắng/thua.':'Kết quả từ battle_completed/battle_aborted gần nhất, ghép với encounter của battle_started trước đó.','bot_events.jsonl');
    if(bt.last.encounter_type || bt.last.encounter_id){
      h+=rowHtml('Quái trận gần nhất',`${esc(bt.last.encounter_type||'?')} ×${esc(bt.last.group_size??'?')} · <span class="mono">${esc(bt.last.encounter_id||'—')}</span>`);
    }
  }else{
    h+=rowHtml('Trận gần nhất',`<span class="muted">Chưa có battle nào trong log</span>`,'Kết quả từ battle_completed/battle_aborted gần nhất trong bot_events.jsonl.','bot_events.jsonl');
  }
  h+=rowHtml('Thành tích nhân vật đang chơi',`${esc(b.name||'—')} (${roleTag}): ${num(b.battles_won)} thắng / ${num(b.battles_lost)} thua${b.win_rate!=null?' ('+b.win_rate+'%)':''} · thua liên tiếp: <b>${b.consecutive_losses??0}</b>`,'Thắng/thua tích lũy và chuỗi thua liên tiếp của RIÊNG nhân vật đang chơi (không cộng gộp main/alt). Xem danh sách nhân vật ở thẻ Nhân vật để so sánh từng nhân vật.','bot_state.json + characters/*.json');
  h+=rowHtml('Trận thua gần nhất',b.last_loss_at?`<span class="mono">${esc(b.last_loss_encounter_id||'—')}</span> · ${tsFmt(b.last_loss_at)} (${relTime(b.last_loss_at,now)})`:'Chưa ghi nhận','Thời điểm và encounter_id của trận thua gần nhất.','bot_state.json');
  h+=rowHtml('Loss guard xử lý',b.loss_guard_handled_at?`${tsFmt(b.loss_guard_handled_at)} (${relTime(b.loss_guard_handled_at,now)})`:'Chưa kích hoạt (0)','Mốc thời gian guard chống thua liên tiếp can thiệp gần nhất.','bot_state.json');
  const r6=bt.recent_6h||{};
  h+=rowHtml('Thống kê 6h qua',`<span class="badge ok">${r6.won??0}W</span><span class="badge ${(r6.lost||0)?'bad':''}">${r6.lost??0}L</span><span class="badge">skip BL ${r6.skipped_bl??0}</span><span class="badge">reject ${r6.rejected??0}</span><span class="badge">drift ${r6.drifted??0}</span>`,'Tóm tắt các sự kiện chiến đấu trong 6 giờ gần nhất từ bot_events.jsonl.','bot_events.jsonl');

  const blList=bl.active||[];
  h+=`<h3>Blacklist encounter còn hiệu lực (${blList.length}) ${tipBtn('Các encounter (id:) hoặc chữ ký map+quái (sig:) bot đang né cho đến mốc hết hạn vì từng thua.','bot_state.json → lost_encounters_until')}</h3>`;
  if(blList.length){
    h+=`<div class="sublist">`+blList.map(x=>`<div class="srow"><span class="sl" title="${attr(x.key)}"><span class="badge warn">${esc(x.kind.toUpperCase())}</span><span class="mono">${esc(x.target)}</span></span><span class="sr">còn <b>${dur(x.remaining_s)}</b> · đến ${tsShort(x.until)}</span></div>`).join('')+`</div>`;
  }else{
    h+=`<div class="empty">Không có encounter nào đang bị blacklist${bl.expired_count?` (${bl.expired_count} mục đã hết hạn)`:''}.</div>`;
  }
  put($('battle'),h);

  // Card 3: Quest & Plan
  const p=d.last_plan;
  h=rowHtml('Tracked quest',`<span class="mono">${esc(b.tracked_quest||'—')}</span>`,'Quest đang được gắn cờ theo dõi trong bot_state.json.','bot_state.json');
  if(p){
    const who=p.char_name?` · <span class="badge">${esc(p.char_name)}</span>`:(p.char_id?` · <span class="mono muted">${esc(p.char_id)}</span>`:'');
    h+=rowHtml('Kế hoạch gần nhất',`<span class="badge info">${esc(p.plan_kind||'—')}</span>${p.quest_id?' <span class="mono">'+esc(p.quest_id)+'</span>':''}${p.monster_id?' · quái '+esc(p.monster_id):''}${who}`,'Quyết định cycle_plan mới nhất bot tự lập cho lượt hành động (nhãn nhân vật là char đã tạo plan đó).','bot_events.jsonl → cycle_plan');
    h+=rowHtml('Bản đồ mục tiêu',`${esc(p.map_id||'—')}${p.target_map && p.target_map!==p.map_id?' → '+esc(p.target_map):''}${p.level!=null?' · Lv'+esc(p.level):''} · ${tsFmt(p.at)}`);
    if(p.reason) h+=rowHtml('Lý do kế hoạch',esc(p.reason));
  }else{
    h+=`<div class="empty">Chưa có sự kiện cycle_plan trong log.</div>`;
  }
  const qs=d.quests||[];
  h+=`<h3>Quest đã nộp (claim) gần đây (${qs.length}) ${tipBtn('Các quest đã hoàn thành và nhận thưởng (gold/xp) ghi trong bot_events.jsonl.','bot_events.jsonl → quest_claimed')}</h3>`;
  h+=qs.length?`<div class="sublist sub-qclaim">`+qs.map(q=>`<div class="srow"><span class="sl mono" title="${attr(q.quest_id)}">${esc(q.quest_id)}${q.char_name?' <span class="badge">'+esc(q.char_name)+'</span>':''}</span><span class="sr"><span class="badge ok">+${esc(q.gold??0)}g</span><span class="badge info">+${esc(q.xp??0)}xp</span> ${tsFmt(q.at)}</span></div>`).join('')+`</div>`:`<div class="empty">Chưa có quest claim nào trong log.</div>`;

  const qev=d.quest_events||[];
  h+=`<h3>Hoạt động quest gần đây (${qev.length}) ${tipBtn('Bao gồm quest_accepted, quest_claimed, quest_resource_harvested, quest_crafted, quest_entity_interacted, quest_visited_map.','bot_events.jsonl')}</h3>`;
  h+=qev.length?`<div class="sublist sub-qev">`+qev.map(e=>`<div class="srow"><span class="sl" title="${attr(e.event+': '+e.detail)}"><span class="badge">${esc(e.event.replace(/^quest_/,''))}</span> ${esc(e.detail)}</span><span class="sr">${tsFmt(e.ts)}</span></div>`).join('')+`</div>`:`<div class="empty">Chưa có hoạt động quest nào.</div>`;
  put($('quest'),h);

  // Card 4: Timer & Session
  const tm=d.timer||{}, t=tm.timer||{}, sv=tm.service||{}, sc=tm.scheduler||{};
  const phase=tm.phase||d.phase||'idle';
  const nextAt=tm.next_session_at!=null?tm.next_session_at:d.next_session_at;
  const nextSrc=tm.next_session_source||d.next_session_source||'';
  h='';
  const phaseBadge=
    phase==='session'?'<span class="badge ok">SESSION</span> Đang chơi (khung 07:10–02:10 VN)':
    phase==='break'?'<span class="badge warn">BREAK</span> Nghỉ giữa phiên · hết break tự chạy tiếp':
    phase==='rest'?'<span class="badge info">REST</span> Nghỉ 02:10–07:10 VN':
    '<span class="badge">IDLE</span> Chờ timer watchdog (07:10–02:10 VN)';
  h+=rowHtml('Trạng thái nhịp',phaseBadge,'Nhịp hiện tại: SESSION (đang chơi), BREAK (process đang chờ hết break để vào phiên kế ngay), REST (ngoài khung 02:10–07:10 VN), IDLE (service dừng trong khung, chờ timer watchdog).','scheduler_state.json + systemd');
  h+=rowHtml('Systemd Timer (Watchdog)',`<span class="badge ${t.ActiveState==='active'?'ok':'bad'}">${esc(t.ActiveState||'?')}</span> ${esc(t.SubState||'')}${tm.next_run?' · tick kế '+tsShort(tm.next_run):''}`,'Timer đóng vai trò starter đầu ngày (07:10+jitter) và watchdog ~30m khôi phục nếu process chết giữa khung; không ngắt phiên đang chạy và không chạy trong 02:10–07:09 VN.','systemctl --user show dawnglass-bot.timer');
  let nextHtml='— (chưa có lịch kế)';
  if(phase==='break' && nextAt){
    nextHtml=`<span class="badge ok">phiên kế sau break</span> ${tsFmt(nextAt)} <span class="muted">(${relTime(nextAt,now)})</span>`;
  }else if(phase==='session'){
    if(nextSrc==='active_session_closing'){
      nextHtml=`<span class="badge warn">đang kết thúc session</span> <span class="muted">(nghỉ 02:10–07:10)</span>`;
    }else{
      nextHtml=`đang chạy session${sc.expected_end_at?' <span class="muted">(dự kiến hết '+tsShort(sc.expected_end_at)+')</span>':''}`;
    }
  }else if(phase==='rest'){
    nextHtml=`<span class="badge info">nghỉ 02:10–07:10</span>${nextAt?' · mở lại '+tsFmt(nextAt)+' <span class="muted">('+relTime(nextAt,now)+')</span>':''}`;
  }else if(nextAt){
    nextHtml=`${tsFmt(nextAt)} <span class="muted">(${relTime(nextAt,now)} · timer watchdog)</span>`;
  }
  h+=rowHtml('Lần chạy kế',nextHtml,'Mốc bắt đầu phiên kế thực sự: khi đang BREAK sẽ trùng chính xác với Break đến (tự vào phiên kế ngay, không chờ tick timer 30m); khi đang SESSION hiển thị giờ dự kiến kết thúc; khi service inactive hiển thị tick timer watchdog; trong 02:10–07:10 hiển thị nghỉ tới 07:10.','scheduler_state.json + systemctl');
  h+=rowHtml('Lần kích hoạt trước',tm.last_trigger?`${tsFmt(tm.last_trigger)} <span class="muted">(${relTime(tm.last_trigger,now)})</span>`:'—','Lần gần nhất timer starter/watchdog kích hoạt service.','systemctl --user show dawnglass-bot.timer');
  const svCls=(sv.ActiveState==='active'||sv.ActiveState==='activating')?'ok':(sv.Result&&sv.Result!=='success'?'bad':'');
  h+=rowHtml('Systemd Service',`<span class="badge ${svCls}">${esc(sv.ActiveState||'?')}</span> ${esc(sv.SubState||'')} · exit ${esc(sv.ExecMainStatus??'?')} · ${esc(sv.Result||'?')}`,'Trạng thái, kết quả và mã thoát của dawnglass-bot.service (Type=simple chạy vòng lặp ngày --day-loop).','systemctl --user show dawnglass-bot.service');
  h+=rowHtml('Phiên hiện tại',sc.session_started_at?`${tsFmt(sc.session_started_at)} · mục tiêu ${dur(sc.session_target_duration_s||0)}${sc.expected_end_at?' (hết '+tsShort(sc.expected_end_at)+')':''}`:'— (không có phiên)','Thời điểm bắt đầu phiên hiện tại và thời lượng mục tiêu ngẫu nhiên (20–40 phút, kẹp trước 02:10 VN).','scheduler_state.json');
  const brkActive=sc.break_until && Number(sc.break_until)>now;
  h+=rowHtml('Break đến',brkActive?`<span class="badge warn">ĐANG NGHỈ</span> ${tsFmt(sc.break_until)} (${relTime(sc.break_until,now)})${phase==='break'?' <span class="muted">· khớp Lần chạy kế</span>':''}`:(phase==='rest'?'— (nghỉ 02:10–07:10)':'— (không có break)'),'Mốc kết thúc nghỉ ngắn (5–15 phút) giữa 2 phiên. Khi process đang chạy --day-loop, hết mốc này bot vào phiên kế ngay và khớp 100% với Lần chạy kế.','scheduler_state.json');
  h+=rowHtml('Phiên hôm nay (Scheduler)',`${num(sc.total_sessions_today)} phiên · ngày <span class="mono">${esc(sc.last_active_date||'—')}</span>`,'Bộ đếm total_sessions_today trong scheduler_state.json (session do scheduler khởi tạo). Có thể thấp hơn "Phiên theo Account" khi có session alt/khôi phục hoặc state reset đầu ngày — xem Account là tổng lượt chọn nhân vật thực tế.','scheduler_state.json');
  const byChar=Object.entries(tm.sessions_by_char||{});
  h+=rowHtml('Phiên theo Account',`${num(tm.sessions_today)} phiên${byChar.length?' ('+byChar.map(([c,n])=>c+': '+n).join(', ')+')':''}`,'Tổng lượt chọn nhân vật (main + alt) đã chạy session trong ngày, theo daily_sessions_by_char trong account_state.json.','account_state.json');
  const mainC=roster.find(c=>c.role==='main');
  const altCs=roster.filter(c=>c.role==='alt');
  const mainTxt=mainC?`${esc(mainC.name)} <span class="mono">${esc(mainC.id)}</span>`:`main <span class="mono">${esc(tm.main_id||'—')}</span>`;
  const altTxt=altCs.length?altCs.map(c=>`${esc(c.name)} <span class="mono">${esc(c.id)}</span>`).join(', '):'0';
  h+=rowHtml('Tài khoản Main / Alt',`main ${mainTxt} · alt: ${altTxt}${tm.last_alt_created_at?' · tạo alt '+tsFmt(tm.last_alt_created_at):''}`,'Tên + ID rút gọn của nhân vật chính (main) và nhân vật phụ (alt). Bot luân phiên session giữa họ theo account_state.json; KPI phía trên chỉ là nhân vật đang chơi.','account_state.json + characters/*.json');
  put($('timer'),h);

  // Card 5: Market & Craft (summary + 2-pane responsive split cho Listings & Price cache)
  const mk=d.market||{};
  h='';
  h+=rowHtml('Đơn đang niêm yết',`<span class="badge ${(mk.listing_count||0)?'ok':''}">${num(mk.listing_count)} listing</span>`,'Số vật phẩm bot đang treo bán trên chợ.','market_state.json → listing_meta');
  h+=rowHtml('Tổng doanh thu / Phí',`<span class="badge ok">${num(mk.sales_total_gold)}g bán</span><span class="badge warn">${num(mk.fees_total_gold)}g phí</span>`,'Tổng vàng thu từ bán chợ và tổng phí niêm yết đã trả.','market_state.json');
  h+=rowHtml('Craft arbitrage',`${num(mk.crafts_count)} craft · lãi ước tính <b>${num(mk.crafts_est_profit)}g</b> · phí ${num(mk.crafts_fee_spent)}g`,'Số lần craft theo chênh lệch giá chợ, lợi nhuận ước tính và phí craft.','market_state.json');
  h+=rowHtml('Market sync gần nhất',mk.last_sync_at?`${tsFmt(mk.last_sync_at)} (${relTime(mk.last_sync_at,now)})`:'—','Lần đồng bộ trạng thái chợ gần nhất của bot.','market_state.json');
  const csk=mk.craft_skip_active||[];
  h+=rowHtml('Craft skip cooldown',csk.length?csk.map(x=>`<span class="badge warn">${esc(x.item)} (${dur(x.remaining_s)})</span>`).join(''):'Không có','Các công thức tạm bỏ qua do chưa có lãi hoặc thiếu thanh khoản.','market_state.json → craft_skip_until');

  const mlist=mk.listings||[];
  const pcs=mk.price_cache||[];
  const sales=mk.sales_history||[];
  const salesTotal=mk.sales_history_total??sales.length;
  const gx=mk.gold_exchange||{};
  const gxList=gx.listings||[];
  const gxSales=gx.sales||[];
  const gxf=v=>(v==null||v===''||!Number.isFinite(Number(v)))?'—':Number(v).toLocaleString('vi-VN',{maximumFractionDigits:6});
  const gxUnit=v=>(v==null||v===''||!Number.isFinite(Number(v)))?'—':Number(v).toLocaleString('vi-VN',{maximumFractionDigits:4});
  const gxCdRem=Number(gx.cooldown_remaining_s||0);
  const gxSwRem=Number(gx.sale_wait_remaining_s||0);
  const gxStatusBadge=gx.paused?'<span class="badge bad">PAUSED</span>':(gx.floor_anomaly?'<span class="badge bad">FLOOR ANOMALY</span>':(gx.last_error?'<span class="badge bad">LỖI</span>':(gxSwRem>0?`<span class="badge info">CHỜ BÁN ${dur(gxSwRem)}</span>`:(gxCdRem>0?`<span class="badge warn">COOLDOWN ${dur(gxCdRem)}</span>`:(gx.last_sync_at?'<span class="badge ok">OK</span>':'<span class="badge">CHƯA SYNC</span>')))));
  const gxSpikeBadge=gx.floor_spike?'<span class="badge info">SPIKE</span>':'';
  const gxMissingBadge=(gx.missing_count||0)>0?`<span class="badge warn">missing ${num(gx.missing_count)}</span>`:'';
  const gxSummary=`${gxStatusBadge}${gxSpikeBadge}${gxMissingBadge} sàn <b>${gxf(gx.floor_unit)}</b> · target <b>${gxf(gx.target_unit)}</b> · Bank <b>${gx.bank_gold!=null?num(gx.bank_gold)+'g':'—'}</b> · ví <b>${gxf(gx.balance_dawn)} DAWN</b>${gx.last_sync_at?' · '+tsShort(gx.last_sync_at):''}`;
  h+=rowHtml('Gold → DAWN',gxSummary,'Trạng thái tự động hóa bán Gold lấy DAWN: giá sàn ngoài hợp lệ, giá mục tiêu (-0,3%), vàng còn trong Bank, số dư DAWN ví và thời gian đồng bộ gần nhất.','dawn_gold_exchange.json');
  if(gx.last_error){
    h+=`<div class="errbox gx-err" id="gx-error-box"><b>Gold Exchange:</b> ${esc(gx.last_error)}${gx.last_error_at?' <span class="muted">('+tsFmt(gx.last_error_at)+')</span>':''}</div>`;
  }
  h+=`<div class="mkt-split mkt-4">`;
  // 1. Đơn niêm yết (giữ nguyên, trên-trái)
  h+=`<div class="mkt-pane" id="mkt-listings-pane"><h3>Đơn niêm yết (${mlist.length})</h3>`;
  if(mlist.length){
    h+=`<div class="sublist">`+mlist.map(l=>{
      const fullTitle=`${l.def_id||'?'} ×${l.qty??'?'} [${l.id}] · ${l.total_price??'?'}g${l.unit_price!=null?' ('+l.unit_price+'g/c)':''} · ${tsFmt(l.listed_at)}${l.reprice_count?' · reprice '+l.reprice_count:''}`;
      return `<div class="srow" title="${attr(fullTitle)}"><span class="sl"><b>${esc(l.def_id||'?')}</b> ×${esc(l.qty??'?')} <span class="badge mono">${esc(l.id)}</span></span><span class="sr"><b>${esc(l.total_price??'?')}g</b>${l.unit_price!=null?' ('+l.unit_price+'g)':''}${l.reprice_count?' · r'+l.reprice_count:''}</span></div>`;
    }).join('')+`</div>`;
  }else{
    h+=`<div class="empty">Chưa có đơn niêm yết.</div>`;
  }
  h+=`</div>`;
  // 2. Đã list Gold → DAWN (thay Price cache, trên-phải)
  const gxTip='Lịch sử tự động hóa Gold Exchange: mỗi lô 3.000 gold từ Account Bank, giá thấp hơn sàn hợp lệ (bỏ lot rác) 0,3%, tối đa 1 lệnh mở; sau khi bán chờ ~5 phút mới list lô kế tiếp (sàn tăng đột ngột ≥10% list/reprice ngay); tự hủy/đăng lại khi sàn đổi (có guard chống spoof & cooldown). Phí người bán 3% trừ khi khớp. Nguồn: dawn_gold_exchange.json (cron 5 phút).';
  h+=`<div class="mkt-pane" id="mkt-gx-list-pane"><h3>Đã list Gold → DAWN (${num(gx.open_count??0)} open · ${num(gx.listings_count??gxList.length)} lần) ${tipBtn(gxTip,'dawn_gold_exchange.json → listings')}</h3>`;
  if(gxList.length){
    h+=`<div class="sublist" id="gx-list-list">`+gxList.map(x=>{
      const st=String(x.status||'open').toLowerCase();
      const badge=st==='open'?'<span class="badge ok">OPEN</span>':(st==='sold'?'<span class="badge info">SOLD</span>':(st==='unknown_missing'?'<span class="badge bad">MISSING</span>':(st==='released'?'<span class="badge warn">RELEASED</span>':'<span class="badge warn">CANCELED</span>')));
      const title=`${tsFmt(x.listed_at)} · ${num(x.gold)}g @ ${gxf(x.price)} DAWN (${gxf(x.unit_price)} DAWN/g) · sàn lúc list ${gxf(x.floor_unit_at_listing)} · ${st}${x.sold_at?' · bán '+tsFmt(x.sold_at):''}${x.net_dawn!=null?' · net '+gxf(x.net_dawn)+' DAWN':''}`;
      return `<div class="srow" title="${attr(title)}"><span class="sl"><span class="mono muted">${tsFmt(x.listed_at)}</span> ${badge} <b>${num(x.gold)}g</b> <span class="muted">@ ${gxUnit(x.unit_price)}/g</span></span><span class="sr"><b>${gxf(x.price)} DAWN</b></span></div>`;
    }).join('')+`</div>`;
  }else{
    h+=`<div class="empty">Chưa có lệnh Gold nào được list.</div>`;
  }
  h+=`</div>`;
  // 3. Đã bán thành công (thu nhỏ kiểu Đơn niêm yết, giữ vị trí dưới-trái)
  const salesTip='Danh sách các giao dịch SOLD được bot ghi nhận khi đồng bộ market_events (lưu tối đa 100 đơn trong state, hiển thị 50 đơn mới nhất). Các giao dịch trước khi bật tính năng chỉ có tổng sales_total_gold.';
  h+=`<div class="mkt-pane mkt-sold" id="mkt-sold-pane"><h3>Đã bán thành công (${num(salesTotal)} đơn · ${num(mk.sales_total_gold)}g) ${tipBtn(salesTip,'market_state.json + market_events')}</h3>`;
  if(sales.length){
    h+=`<div class="sublist" id="mkt-sold-list">`+sales.map(s=>{
      const label=s.name||s.def_id||'?';
      const showDef=s.def_id && String(s.def_id).toLowerCase()!==String(label).toLowerCase();
      const upTxt=s.unit_price!=null?` (${fmtP(s.unit_price)}g/c)`:'' ;
      const buyerTxt=s.buyer?` · mua: ${s.buyer}`:'';
      const charTxt=s.char_name?` · ${s.char_name}`:'';
      const fullTitle=`${tsFmt(s.ts)} · ${label}${showDef?' ['+s.def_id+']':''} ×${s.qty??'?'} → +${num(s.total_gold)}g${upTxt}${buyerTxt}${charTxt}${s.event_id?' · ev:'+s.event_id:''}`;
      return `<div class="srow" title="${attr(fullTitle)}"><span class="sl"><span class="mono muted">${tsFmt(s.ts)}</span> <b>${esc(label)}</b>${showDef?` <span class="muted mono">${esc(s.def_id)}</span>`:''} ×${esc(s.qty??'?')}${s.buyer?` <span class="badge info">${esc(s.buyer)}</span>`:''}</span><span class="sr"><b class="sold-gold">+${num(s.total_gold)}g</b>${s.unit_price!=null?` <span class="muted">(${esc(fmtP(s.unit_price))}g)</span>`:''}</span></div>`;
    }).join('')+`</div>`;
  }else{
    h+=`<div class="empty">Chưa có giao dịch nào được ghi từ khi bật lịch sử (các đơn cũ chỉ có tổng).</div>`;
  }
  h+=`</div>`;
  // 4. Đã bán Gold → DAWN (góc còn lại, dưới-phải)
  h+=`<div class="mkt-pane" id="mkt-gx-sold-pane"><h3>Đã bán Gold → DAWN (${num(gx.sales_count??gxSales.length)} đơn · ${gxf(gx.balance_dawn)} DAWN trong ví)</h3>`;
  if(gxSales.length){
    h+=`<div class="sublist" id="gx-sold-list">`+gxSales.map(s=>{
      const title=`${tsFmt(s.sold_at)} · bán ${num(s.gold)}g @ ${gxf(s.unit_price)} DAWN/g → ${gxf(s.price)} DAWN gross · phí ${gxf(s.fee_dawn)} · net ${gxf(s.net_dawn)} DAWN · id ${s.id}`;
      return `<div class="srow" title="${attr(title)}"><span class="sl"><span class="mono muted">${tsFmt(s.sold_at)}</span> <b>${num(s.gold)}g</b> <span class="muted">@ ${gxUnit(s.unit_price)}/g</span></span><span class="sr"><b class="sold-gold">+${gxf(s.net_dawn)} DAWN</b></span></div>`;
    }).join('')+`</div>`;
  }else{
    h+=`<div class="empty">Chưa có lệnh Gold nào khớp bán.</div>`;
  }
  h+=`</div>`;
  h+=`</div>`;
  put($('market'),h);

  // Card 6: Health & State freshness
  h='';
  const staleWarn=hl.state_age_s!=null && hl.state_age_s>1800;
  h+=rowHtml('Độ mới bot_state',`<span class="badge ${staleWarn?'warn':'ok'}">${hl.state_age_s!=null?dur(hl.state_age_s)+' trước':'—'}</span> ${tsFmt(hl.bot_state_updated_at)}`,'Khoảng thời gian từ lần bot ghi state gần nhất. Giữa các phiên timer số này sẽ tăng dần và là bình thường.','bot_state.json');
  h+=rowHtml('Mốc cập nhật state khác',`acc ${tsShort(hl.account_updated_at)} · sch ${tsShort(hl.scheduler_mtime)} · mkt ${tsShort(hl.market_updated_at)}`,'Thời điểm ghi gần nhất của account_state, scheduler_state và market_state.','state/*.json');
  const lva=hl.log_levels_all||{}, lv6=hl.log_levels_6h||{};
  h+=rowHtml('Tổng log toàn bộ file',`<span class="badge info">INFO ${num(lva.INFO||0)}</span><span class="badge ${(lva.WARN||0)?'warn':''}">WARN ${num(lva.WARN||0)}</span><span class="badge ${(lva.ERROR||0)?'bad':''}">ERROR ${num(lva.ERROR||0)}</span> · tổng <b>${num(d.event_count_total)}</b>`,'Tổng số sự kiện hiện có trong bot_events.jsonl (file '+((hl.log_size_bytes||0)/1024).toFixed(1)+' KB).','bot_events.jsonl');
  h+=rowHtml('Phân bố log 6h qua',`<span class="badge info">INFO ${num(lv6.INFO||0)}</span><span class="badge ${(lv6.WARN||0)?'warn':''}">WARN ${num(lv6.WARN||0)}</span><span class="badge ${(lv6.ERROR||0)?'bad':''}">ERROR ${num(lv6.ERROR||0)}</span>`,'Số sự kiện theo mức log trong 6 giờ gần nhất.','bot_events.jsonl');
  h+=rowHtml('Vòng lặp / Blacklist',`no_safe (10m): <b>${num(hl.loop_no_safe_10m)}</b> · blacklist active: <b>${num(hl.active_blacklist_count)}</b>`,'Đếm sự kiện no_safe_encounter_available trong 10 phút gần đây và số blacklist đang hiệu lực.','bot_events.jsonl + bot_state.json');
  if(hl.last_warn){
    h+=rowHtml('WARN gần nhất',`<span class="badge warn">${esc(hl.last_warn.event)}</span> ${tsFmt(hl.last_warn.ts)} · <span class="muted">${esc(hl.last_warn.detail.slice(0,100))}</span>`,'Cảnh báo gần nhất xuất hiện trong toàn bộ file log.','bot_events.jsonl');
  }
  if(hl.last_error_event){
    const errResolved=!!hl.last_error_event_resolved && !b.last_error_active && !(b.consecutive_errors||0);
    h+=rowHtml('ERROR gần nhất',`<span class="badge ${errResolved?'':'bad'}">${esc(hl.last_error_event.event)}</span>${errResolved?'<span class="badge ok">đã qua</span>':''} ${tsFmt(hl.last_error_event.ts)} · <span class="muted">${esc(hl.last_error_event.detail.slice(0,100))}</span>`,'Lỗi nghiêm trọng gần nhất xuất hiện trong toàn bộ file log (lịch sử).','bot_events.jsonl');
  }
  const top6=hl.top_events_6h||[];
  h+=`<h3>Top event trong 6h gần nhất ${tipBtn('Các loại sự kiện xuất hiện nhiều nhất trong 6 giờ qua.','bot_events.jsonl')}</h3>`;
  h+=top6.length?`<div class="chips">${top6.map(([ev,cnt])=>`<span class="badge mono">${esc(ev)} <b>×${cnt}</b></span>`).join('')}</div>`:`<div class="empty">Không có sự kiện nào trong 6h qua.</div>`;
  put($('health'),h);
}

// Click vào alert ribbon hoặc nút +N cảnh báo -> mở modal xem đầy đủ
$('alerts').addEventListener('click',e=>{
  if(e.target.closest('.alert,.alert-more')) openModal('modal-alerts');
});

/* ── Full Log Viewer (paginated via /api/board/logs, never clobbered by 5s poll) ── */
const logState={
  initialized:false,
  loading:false,
  loadingAll:false,
  level:'',
  event:'',
  q:'',
  limit:200,
  offset:0,
  total:0,
  totalAll:0,
  knownTotal:0,
  latestSeq:0,
  hasMore:false,
  items:[],
  rawBySeq:new Map(),
};

function buildEventRow(ev){
  logState.rawBySeq.set(ev.seq, ev.raw);
  const div=document.createElement('div');
  div.className='ev';
  div.dataset.seq=String(ev.seq);
  const tsText=tsFmt(ev.ts);
  const isoTitle=ev.ts_raw?String(ev.ts_raw):tsText;
  const det=ev.detail||'—';
  div.innerHTML=
    `<div class="ev-top">`+
      `<span class="seq">#${ev.seq}</span>`+
      `<span class="t" title="${attr(isoTitle)}">${esc(tsText)}</span>`+
      `<span class="lv ${esc(ev.level)}">${esc(ev.level)}</span>`+
      `<span class="en" title="${attr(ev.event)}">${esc(ev.event)}</span>`+
      `<span class="dt" title="${attr(det)}">${esc(det)}</span>`+
      `<button type="button" class="raw-btn" data-seq="${ev.seq}" aria-expanded="false">JSON</button>`+
    `</div>`;
  return div;
}

function updateLogControls(data){
  if(data && data.levels){
    const lvs=data.levels;
    $('lv-pills').querySelectorAll('.lv-btn').forEach(btn=>{
      const lv=btn.dataset.lv;
      if(!lv) btn.textContent=`Tất cả (${num(data.total_all)})`;
      else btn.textContent=`${lv} (${num(lvs[lv]||0)})`;
      btn.classList.toggle('on', lv===logState.level);
    });
  }
  if(data && Array.isArray(data.event_types)){
    const sel=$('log-ev');
    const cur=logState.event;
    const sig=data.event_types.map(x=>x[0]+':'+x[1]).join('|');
    if(sel._sig!==sig){
      sel._sig=sig;
      sel.innerHTML=`<option value="">Tất cả loại event (${data.event_types.length} loại)</option>`+
        data.event_types.map(([name,cnt])=>`<option value="${attr(name)}">${esc(name)} (${cnt})</option>`).join('');
      sel.value=cur;
    }
  }
  const shown=logState.items.length;
  const filtered=(logState.level||logState.event||logState.q);
  $('log-count').innerHTML=
    `Hiển thị <b>${num(shown)}</b> / <b>${num(logState.total)}</b> event`+
    (filtered?` <span class="muted">(tổng ${num(logState.totalAll)} trong file)</span>`:'');

  const rem=Math.max(0,logState.total - shown);
  const btnMore=$('log-more');
  const btnAll=$('log-all');
  btnMore.disabled=logState.loading || !logState.hasMore;
  btnAll.disabled=logState.loading || !logState.hasMore;
  btnMore.textContent=logState.hasMore?`Tải thêm (+${Math.min(logState.limit,rem)})`:'Đã hết dữ liệu';
  if(!logState.loadingAll){
    btnAll.textContent=logState.hasMore?`Tải tất cả (còn ${num(rem)} event)`:'Đã tải đủ tất cả';
  }
}

async function fetchLogs({reset=false, customLimit=null}={}){
  if(logState.loading) return false;
  logState.loading=true;
  const box=$('actions');
  if(reset){
    logState.offset=0;
    logState.items=[];
    logState.rawBySeq.clear();
    box.innerHTML='<div class="empty" style="padding:10px">đang tải log…</div>';
  }
  updateLogControls();
  const lim=customLimit || logState.limit;
  const params=new URLSearchParams({
    offset:String(logState.offset),
    limit:String(lim),
  });
  if(logState.level) params.set('level',logState.level);
  if(logState.event) params.set('event',logState.event);
  if(logState.q) params.set('q',logState.q);

  try{
    const r=await fetch('/api/board/logs?'+params.toString()+'&_='+Date.now(),{cache:'no-store'});
    if(!r.ok) throw new Error('HTTP '+r.status);
    const data=await r.json();
    logState.initialized=true;
    logState.total=data.total||0;
    logState.totalAll=data.total_all||0;
    logState.knownTotal=data.total_all||0;
    if(reset){
      logState.latestSeq=Number(data.latest_seq||0);
    }else{
      logState.latestSeq=Math.max(Number(logState.latestSeq||0), Number(data.latest_seq||0));
    }
    logState.hasMore=Boolean(data.has_more);

    const evs=data.events||[];
    if(reset) box.innerHTML='';
    if(evs.length){
      const frag=document.createDocumentFragment();
      for(const ev of evs){
        logState.items.push(ev);
        frag.appendChild(buildEventRow(ev));
      }
      box.appendChild(frag);
      logState.offset+=evs.length;
    }else if(reset){
      box.innerHTML='<div class="empty" style="padding:12px">Không tìm thấy event nào khớp bộ lọc hiện tại.</div>';
    }
    logState.loading=false;
    updateLogControls(data);
    return true;
  }catch(e){
    logState.loading=false;
    if(reset) box.innerHTML=`<div class="empty" style="padding:10px;color:#ffb3b3">Lỗi tải log: ${esc(e)}</div>`;
    updateLogControls();
    return false;
  }
}

async function loadAllLogs(){
  if(logState.loading || logState.loadingAll || !logState.hasMore) return;
  logState.loadingAll=true;
  const btnAll=$('log-all');
  let safety=0;
  while(logState.hasMore && safety<30){
    safety++;
    btnAll.textContent=`Đang tải ${num(logState.items.length)} / ${num(logState.total)}…`;
    const ok=await fetchLogs({reset:false, customLimit:1000});
    if(!ok) break;
    await new Promise(r=>setTimeout(r,20));
  }
  logState.loadingAll=false;
  updateLogControls();
}

// Incremental auto-refresh: prepend new events every poll (filters & scroll preserved)
async function fetchNewLogs(){
  if(!logState.initialized || logState.loading || logState.loadingAll) return;
  const box=$('actions');
  try{
    const params=new URLSearchParams({
      offset:'0', limit:'500', order:'desc', since_seq:String(logState.latestSeq||0),
    });
    if(logState.level) params.set('level',logState.level);
    if(logState.event) params.set('event',logState.event);
    if(logState.q) params.set('q',logState.q);
    const r=await fetch('/api/board/logs?'+params.toString()+'&_='+Date.now(),{cache:'no-store'});
    if(!r.ok) return;
    const data=await r.json();
    const latest=Number(data.latest_seq||0);
    const evs=(data.events||[]).filter(e=>Number(e.seq)>Number(logState.latestSeq||0));
    if(!evs.length){
      if(latest>logState.latestSeq) logState.latestSeq=latest;
      if(data.total!==logState.total || data.total_all!==logState.totalAll){
        logState.total=data.total||0; logState.totalAll=data.total_all||0;
        logState.hasMore=logState.items.length<logState.total;
        updateLogControls(data);
      }
      return;
    }
    if(data.has_more){ fetchLogs({reset:true}); return; }
    const prevH=box.scrollHeight, prevTop=box.scrollTop;
    if(logState.items.length===0) box.innerHTML='';
    const frag=document.createDocumentFragment();
    for(const ev of evs) frag.appendChild(buildEventRow(ev));
    box.insertBefore(frag, box.firstChild);
    logState.items=evs.concat(logState.items);
    logState.offset=logState.items.length;
    logState.total=data.total||logState.total;
    logState.totalAll=data.total_all||logState.totalAll;
    logState.knownTotal=logState.totalAll;
    logState.latestSeq=Math.max(Number(logState.latestSeq||0), latest, ...evs.map(e=>Number(e.seq)));
    logState.hasMore=logState.items.length<logState.total;
    if(prevTop>8){
      box.scrollTop=prevTop+(box.scrollHeight-prevH);
    }else{
      box.scrollTop=0;
    }
    updateLogControls(data);
  }catch(e){ /* silent; next 5s poll retries */ }
}

// Delegated click for expanding raw JSON per log row
$('actions').addEventListener('click',e=>{
  const btn=e.target.closest('.raw-btn');
  if(!btn) return;
  const seq=Number(btn.dataset.seq);
  const row=btn.closest('.ev');
  if(!row) return;
  const existing=row.querySelector('.ev-raw');
  if(existing){
    existing.remove();
    btn.setAttribute('aria-expanded','false');
    btn.textContent='JSON';
  }else{
    const raw=logState.rawBySeq.get(seq);
    const pre=document.createElement('pre');
    pre.className='ev-raw';
    pre.textContent=JSON.stringify(raw||{},null,2);
    row.appendChild(pre);
    btn.setAttribute('aria-expanded','true');
    btn.textContent='Ẩn JSON';
  }
});

// Filter bindings
$('lv-pills').addEventListener('click',e=>{
  const btn=e.target.closest('.lv-btn');
  if(!btn) return;
  logState.level=btn.dataset.lv||'';
  fetchLogs({reset:true});
});
$('log-ev').addEventListener('change',e=>{
  logState.event=e.target.value||'';
  fetchLogs({reset:true});
});
$('log-limit').addEventListener('change',e=>{
  logState.limit=Number(e.target.value)||200;
  fetchLogs({reset:true});
});
let qTimer=null;
$('log-q').addEventListener('input',e=>{
  clearTimeout(qTimer);
  const val=e.target.value.trim();
  qTimer=setTimeout(()=>{
    if(logState.q!==val){logState.q=val;fetchLogs({reset:true});}
  },260);
});
$('log-q').addEventListener('keydown',e=>{
  if(e.key==='Enter'){
    clearTimeout(qTimer);
    logState.q=e.target.value.trim();
    fetchLogs({reset:true});
  }
});
$('log-reload').addEventListener('click',()=>fetchLogs({reset:true}));
$('log-reset').addEventListener('click',()=>{
  logState.level='';logState.event='';logState.q='';
  $('log-ev').value='';$('log-q').value='';
  fetchLogs({reset:true});
});
$('log-more').addEventListener('click',()=>fetchLogs({reset:false}));
$('log-all').addEventListener('click',()=>loadAllLogs());
$('log-top').addEventListener('click',()=>{$('actions').scrollTop=0;});

/* ── Overview polling (5s) ── */
async function tick(){
  try{
    const r=await fetch('/api/board?_='+Date.now(),{cache:'no-store'});
    if(!r.ok) throw new Error('HTTP '+r.status);
    render(await r.json());
    fetchNewLogs();
  }catch(e){
    $('live').className='pill err';
    $('clock').textContent='mất kết nối: '+e;
  }
}
tick();
fetchLogs({reset:true});
setInterval(tick,5000);

$('refresh').addEventListener('click',async e=>{
  const b=e.currentTarget;
  b.classList.add('spin');
  await Promise.all([tick(), fetchLogs({reset:true})]);
  b.classList.remove('spin');
});
</script></body></html>
"""
