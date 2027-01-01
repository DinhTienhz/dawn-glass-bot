"""Human-like timing, active-hours gate, session/break cadence, and process locking."""
from __future__ import annotations

import datetime
import fcntl
import json
import math
import os
import random
import threading
import time
from dataclasses import dataclass, asdict
from pathlib import Path
from typing import Any, Callable, Optional
from zoneinfo import ZoneInfo

from .config import ScheduleConfig


class ProcessLock:
    """Non-blocking single-instance lock to prevent duplicate bot runs / multi-session overlap."""

    def __init__(self, lock_path: Path):
        self.lock_path = lock_path
        self._fp: Optional[Any] = None

    def acquire(self) -> bool:
        self.lock_path.parent.mkdir(parents=True, exist_ok=True)
        # Open without truncating first so a competing process never clobbers the holder's PID
        fd = os.open(str(self.lock_path), os.O_CREAT | os.O_RDWR, 0o600)
        fp = os.fdopen(fd, "r+")
        try:
            fcntl.flock(fp.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            fp.seek(0)
            fp.truncate()
            fp.write(f"{os.getpid()}\n")
            fp.flush()
            self._fp = fp
            return True
        except BlockingIOError:
            fp.close()
            return False

    def release(self) -> None:
        if self._fp is not None:
            try:
                fcntl.flock(self._fp.fileno(), fcntl.LOCK_UN)
            finally:
                self._fp.close()
                self._fp = None

    def __enter__(self) -> "ProcessLock":
        if not self.acquire():
            raise RuntimeError(f"Another DawnGlass bot instance holds lock {self.lock_path}")
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self.release()


@dataclass
class SchedulerState:
    session_started_at: float = 0.0
    session_target_duration_s: float = 0.0
    break_until: float = 0.0
    total_sessions_today: int = 0
    last_active_date: str = ""
    last_action_at: float = 0.0


class HumanScheduler:
    """Enforces active hours, randomized session/break cycles, and human-like action delays."""

    def __init__(
        self,
        config: ScheduleConfig,
        state_path: Optional[Path] = None,
        rng: Optional[random.Random] = None,
        clock: Optional[Callable[[], float]] = None,
    ):
        self.config = config
        self.state_path = state_path
        self.rng = rng or random.Random()
        self._clock = clock
        self.tz = ZoneInfo(config.timezone)
        self.state = self._load_state()

    def _now(self) -> float:
        return float(self._clock()) if self._clock is not None else time.time()

    @staticmethod
    def _safe_nonneg_float(val: Any, default: float = 0.0) -> float:
        try:
            f = float(val)
        except (TypeError, ValueError):
            return default
        if not math.isfinite(f) or f < 0.0:
            return default
        return f

    @staticmethod
    def _safe_nonneg_int(val: Any, default: int = 0) -> int:
        try:
            i = int(val)
        except (TypeError, ValueError):
            return default
        return i if i >= 0 else default

    def _load_state(self) -> SchedulerState:
        if self.state_path and self.state_path.exists():
            try:
                raw = json.loads(self.state_path.read_text())
                if not isinstance(raw, dict):
                    return SchedulerState()
                return SchedulerState(
                    session_started_at=self._safe_nonneg_float(raw.get("session_started_at", 0.0)),
                    session_target_duration_s=self._safe_nonneg_float(raw.get("session_target_duration_s", 0.0)),
                    break_until=self._safe_nonneg_float(raw.get("break_until", 0.0)),
                    total_sessions_today=self._safe_nonneg_int(raw.get("total_sessions_today", 0)),
                    last_active_date=str(raw.get("last_active_date", "") or ""),
                    last_action_at=self._safe_nonneg_float(raw.get("last_action_at", 0.0)),
                )
            except Exception:
                pass
        return SchedulerState()

    def save_state(self) -> None:
        if not self.state_path:
            return
        self.state_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.state_path.parent / f".{self.state_path.name}.{os.getpid()}.tmp"
        payload = json.dumps(asdict(self.state), indent=2) + "\n"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(payload)
            f.flush()
            try:
                os.fsync(f.fileno())
            except OSError:
                pass
        os.replace(tmp, self.state_path)

    def now_local(self, now_ts: Optional[float] = None) -> datetime.datetime:
        ts = self._now() if now_ts is None else now_ts
        return datetime.datetime.fromtimestamp(ts, tz=self.tz)

    def is_within_active_hours(self, now_ts: Optional[float] = None) -> bool:
        dt = self.now_local(now_ts)
        if self.config.is_full_day():
            return True
        start_m = self.config.start_minutes()
        end_m = self.config.end_minutes()
        if start_m == end_m:
            return False
        cur_m = dt.hour * 60 + dt.minute
        if start_m < end_m:
            return start_m <= cur_m < end_m
        # Overnight active window (e.g., 07:10 -> 02:10 next day; rest 02:10 -> 07:10)
        return cur_m >= start_m or cur_m < end_m

    def active_window_end_local(self, now_ts: Optional[float] = None) -> Optional[datetime.datetime]:
        """Return the local datetime when the current active window ends, or None if outside/full-day."""
        ts = self._now() if now_ts is None else now_ts
        if not self.is_within_active_hours(ts) or self.config.is_full_day():
            return None
        dt = self.now_local(ts)
        start_m = self.config.start_minutes()
        end_m = self.config.end_minutes()
        end_h = int(self.config.active_end_hour)
        end_min = int(self.config.active_end_minute or 0)
        if start_m < end_m:
            return datetime.datetime(
                dt.year, dt.month, dt.day, end_h, end_min, 0, 0, tzinfo=self.tz
            )
        cur_m = dt.hour * 60 + dt.minute
        end_date = dt.date() + datetime.timedelta(days=1) if cur_m >= start_m else dt.date()
        return datetime.datetime(
            end_date.year, end_date.month, end_date.day, end_h, end_min, 0, 0, tzinfo=self.tz
        )

    def active_window_remaining_seconds(self, now_ts: Optional[float] = None) -> float:
        """Seconds remaining until the active window closes (0.0 when outside active hours)."""
        ts = self._now() if now_ts is None else now_ts
        if not self.is_within_active_hours(ts):
            return 0.0
        if self.config.is_full_day():
            return 86400.0
        dt = self.now_local(ts)
        end_dt = self.active_window_end_local(ts)
        if end_dt is None:
            return 0.0
        return max(0.0, (end_dt - dt).total_seconds())

    def outside_active_hours_reason(self, now_ts: Optional[float] = None) -> str:
        dt = self.now_local(now_ts)
        return (
            f"outside_active_hours ({dt.strftime('%H:%M')} not in "
            f"{self.config.active_window_str()} {self.config.timezone}; "
            f"rest {self.config.rest_window_str()})"
        )

    def clamp_delay_to_active_window(self, delay_s: float, now_ts: Optional[float] = None) -> float:
        """Clamp a sleep/delay so it never extends past the end of the active window."""
        if delay_s <= 0.0:
            return 0.0
        if self.config.is_full_day():
            return delay_s
        rem = self.active_window_remaining_seconds(now_ts)
        if rem <= 0.0:
            return 0.0
        return min(delay_s, rem)

    def clear_for_rest(self, now_ts: Optional[float] = None) -> None:
        """Clear active session and break_until cleanly when entering rest or ending day-loop."""
        changed = (
            self.state.session_started_at != 0.0
            or self.state.session_target_duration_s != 0.0
            or self.state.break_until != 0.0
        )
        self.state.session_started_at = 0.0
        self.state.session_target_duration_s = 0.0
        self.state.break_until = 0.0
        if now_ts is not None:
            self.state.last_action_at = float(now_ts)
        if changed or (self.state_path and not self.state_path.exists()):
            self.save_state()

    def can_start_new_session_at(self, target_ts: float) -> tuple[bool, str]:
        """Return whether a fresh session can legally start at `target_ts` before active window closes."""
        ts = float(target_ts)
        if not self.is_within_active_hours(ts):
            return False, self.outside_active_hours_reason(ts)
        if self.config.is_full_day():
            return True, "ok"
        min_session_s = max(0.0, float(self.config.min_session_minutes) * 60.0)
        rem_window_s = self.active_window_remaining_seconds(ts)
        if rem_window_s < min_session_s:
            return (
                False,
                f"insufficient_active_window ({int(rem_window_s)}s remaining < "
                f"{int(min_session_s)}s min_session before rest {self.config.rest_window_str()} "
                f"{self.config.timezone})",
            )
        return True, "ok"

    def wait_for_break(
        self,
        break_until: float,
        *,
        stop_event: Optional[threading.Event] = None,
        clock: Optional[Callable[[], float]] = None,
        sleeper: Optional[Callable[[float], None]] = None,
        chunk_s: float = 5.0,
    ) -> tuple[bool, str]:
        """Sleep until `break_until` in short interruptible chunks, stopping cleanly at rest boundary or stop_event."""
        get_now = clock or self._now
        step_cap = max(0.05, float(chunk_s))
        target = float(break_until)

        while True:
            if stop_event is not None and stop_event.is_set():
                return False, "stop_requested"
            now = float(get_now())
            if not self.is_within_active_hours(now):
                return False, self.outside_active_hours_reason(now)
            rem = target - now
            if rem <= 0.0:
                return True, "break_elapsed"
            if not self.config.is_full_day():
                win_rem = self.active_window_remaining_seconds(now)
                if win_rem <= 0.0:
                    return False, self.outside_active_hours_reason(now)
                step = min(step_cap, rem, win_rem)
            else:
                step = min(step_cap, rem)
            if step <= 0.0:
                return False, self.outside_active_hours_reason(now)
            if sleeper is not None:
                sleeper(step)
            elif stop_event is not None:
                if stop_event.wait(timeout=step):
                    return False, "stop_requested"
            else:
                time.sleep(step)

    def can_play(self, now_ts: Optional[float] = None, mutate: bool = True) -> tuple[bool, str]:
        """Return (allowed, reason). Persists session/break transitions when mutate=True."""
        ts = self._now() if now_ts is None else now_ts
        dt = self.now_local(ts)
        today = dt.strftime("%Y-%m-%d")

        if mutate and self.state.last_active_date != today:
            self.state.last_active_date = today
            self.state.total_sessions_today = 0

        # Guard against clock skew or corrupt future/invalid timestamps locking the scheduler forever
        max_reasonable_break_s = max(self.config.max_break_minutes * 60.0, 60.0) + 300.0
        max_reasonable_session_s = max(self.config.max_session_minutes * 60.0, 60.0) + 300.0
        state_sanitized = False
        if not math.isfinite(self.state.break_until) or self.state.break_until < 0.0 or self.state.break_until > ts + max_reasonable_break_s:
            if mutate:
                self.state.break_until = 0.0
                state_sanitized = True
        if (
            not math.isfinite(self.state.session_started_at)
            or not math.isfinite(self.state.session_target_duration_s)
            or self.state.session_started_at < 0.0
            or self.state.session_target_duration_s < 0.0
            or self.state.session_started_at > ts + 60.0
            or self.state.session_target_duration_s > max_reasonable_session_s
        ):
            if mutate:
                self.state.session_started_at = 0.0
                self.state.session_target_duration_s = 0.0
                state_sanitized = True
        if state_sanitized and mutate:
            self.save_state()

        if not self.is_within_active_hours(ts):
            if mutate and (
                self.state.session_started_at > 0
                or self.state.session_target_duration_s > 0
                or self.state.break_until > 0
            ):
                # Cleanly terminate any active session or break that reached the rest boundary
                self.state.session_started_at = 0.0
                self.state.session_target_duration_s = 0.0
                self.state.break_until = 0.0
                self.save_state()
            return False, self.outside_active_hours_reason(ts)

        if (
            math.isfinite(self.state.break_until)
            and ts < self.state.break_until
            and self.state.break_until <= ts + max_reasonable_break_s
        ):
            if mutate and (self.state.session_started_at > 0 or self.state.session_target_duration_s > 0):
                self.state.session_started_at = 0.0
                self.state.session_target_duration_s = 0.0
                self.save_state()
            rem = int(self.state.break_until - ts)
            return False, f"on_human_break ({rem}s remaining)"

        rem_window_s = self.active_window_remaining_seconds(ts)

        # Start a new session window if none active or previous ended cleanly
        session_active = (
            math.isfinite(self.state.session_started_at)
            and math.isfinite(self.state.session_target_duration_s)
            and 0 < self.state.session_started_at <= ts + 60.0
            and 0 < self.state.session_target_duration_s <= max_reasonable_session_s
            and (ts - self.state.session_started_at) < self.state.session_target_duration_s
        )
        if session_active and not self.config.is_full_day():
            # Clamp an already-running session (e.g. loaded from prior state) to never exceed active end
            max_end_ts = ts + rem_window_s
            cur_end_ts = self.state.session_started_at + self.state.session_target_duration_s
            if cur_end_ts > max_end_ts + 0.5 and mutate:
                self.state.session_target_duration_s = max(0.0, max_end_ts - self.state.session_started_at)
                self.save_state()

        if not session_active:
            if (
                math.isfinite(self.state.session_started_at)
                and math.isfinite(self.state.session_target_duration_s)
                and 0 < self.state.session_started_at <= ts + 60.0
                and 0 < self.state.session_target_duration_s <= max_reasonable_session_s
            ):
                # Session window elapsed. Measure the post-session break from when the session
                # actually ended so an already-idle bot (e.g. after --play-loop or overnight)
                # doesn't waste a fresh timer slot entering a brand-new break with cycles=0.
                session_end_ts = self.state.session_started_at + self.state.session_target_duration_s
                break_s = self.rng.uniform(
                    self.config.min_break_minutes * 60.0,
                    self.config.max_break_minutes * 60.0,
                )
                break_target = session_end_ts + break_s
                if not self.config.is_full_day():
                    end_dt = self.active_window_end_local(ts)
                    if end_dt is not None:
                        break_target = min(break_target, end_dt.timestamp())
                if ts < break_target:
                    rem_break = max(1, int(break_target - ts))
                    if mutate:
                        self.state.break_until = break_target
                        self.state.session_started_at = 0.0
                        self.state.session_target_duration_s = 0.0
                        self.save_state()
                    return False, f"session_complete_entering_break ({rem_break}s)"
                # Break already elapsed while idle -> clear stale window and start fresh session
                if mutate:
                    self.state.break_until = 0.0
                    self.state.session_started_at = 0.0
                    self.state.session_target_duration_s = 0.0

            min_session_s = max(0.0, float(self.config.min_session_minutes) * 60.0)
            max_session_s = max(min_session_s, float(self.config.max_session_minutes) * 60.0)
            if not self.config.is_full_day() and rem_window_s < min_session_s:
                if mutate and (
                    self.state.session_started_at > 0
                    or self.state.session_target_duration_s > 0
                    or self.state.break_until > 0
                ):
                    self.state.session_started_at = 0.0
                    self.state.session_target_duration_s = 0.0
                    self.state.break_until = 0.0
                    self.save_state()
                return (
                    False,
                    f"insufficient_active_window ({int(rem_window_s)}s remaining < "
                    f"{int(min_session_s)}s min_session before rest {self.config.rest_window_str()} "
                    f"{self.config.timezone})",
                )

            # Begin fresh session (20-40 min, clamped to active window end)
            if mutate:
                sampled_s = self.rng.uniform(min_session_s, max_session_s)
                target_s = sampled_s if self.config.is_full_day() else min(sampled_s, rem_window_s)
                self.state.session_started_at = ts
                self.state.session_target_duration_s = target_s
                self.state.break_until = 0.0
                self.state.total_sessions_today += 1
                self.state.last_action_at = ts
                self.save_state()
        elif mutate:
            self.state.last_action_at = ts

        return True, "active_session"

    def end_session_with_break(
        self,
        *,
        now_ts: Optional[float] = None,
        min_break_s: Optional[float] = None,
        max_break_s: Optional[float] = None,
    ) -> dict[str, Any]:
        """Gracefully end the active session, clear session_started_at, and record a valid break_until.

        Respects the active window (e.g. 07:10-02:10 VN): never schedules break_until past the
        active-window close (02:10), and clears break_until cleanly if already in the rest window.
        """
        ts = self._now() if now_ts is None else float(now_ts)
        self.state.session_started_at = 0.0
        self.state.session_target_duration_s = 0.0
        self.state.last_action_at = ts

        if not self.is_within_active_hours(ts):
            self.state.break_until = 0.0
            self.save_state()
            return {
                "break_until": 0.0,
                "break_seconds": 0,
                "outside_active_hours": True,
            }

        lo = (
            max(0.0, float(min_break_s))
            if min_break_s is not None
            else max(0.0, float(self.config.min_break_minutes) * 60.0)
        )
        hi = (
            max(lo, float(max_break_s))
            if max_break_s is not None
            else max(lo, float(self.config.max_break_minutes) * 60.0)
        )
        break_s = self.rng.uniform(lo, hi) if hi > lo else lo
        if not self.config.is_full_day():
            rem_s = self.active_window_remaining_seconds(ts)
            break_s = min(break_s, rem_s)

        if break_s > 0.0:
            self.state.break_until = ts + break_s
        else:
            self.state.break_until = 0.0
        self.save_state()
        return {
            "break_until": self.state.break_until,
            "break_seconds": max(0, int(round(break_s))),
            "outside_active_hours": False,
        }

    def sample_action_delay(self) -> float:
        """Sample a non-uniform human-like delay between actions (mostly 0.4-3s, rare micro-pause)."""
        if self.rng.random() < self.config.micro_pause_prob:
            return round(
                self.rng.uniform(self.config.micro_pause_min_s, self.config.micro_pause_max_s),
                3,
            )
        # Skewed beta/triangular distribution avoids uniform machine cadence
        lo = self.config.action_delay_min_s
        hi = self.config.action_delay_max_s
        mode = lo + (hi - lo) * 0.32
        return round(self.rng.triangular(lo, hi, mode), 3)

    def should_do_random_side_action(self, now_ts: Optional[float] = None) -> bool:
        if not self.is_within_active_hours(now_ts):
            return False
        if not self.config.is_full_day():
            min_buf = max(self.config.micro_pause_max_s, self.config.action_delay_max_s) + 5.0
            if self.active_window_remaining_seconds(now_ts) <= min_buf:
                return False
        return self.rng.random() < self.config.random_side_action_prob

    def should_skip_tick_naturally(self) -> bool:
        return self.rng.random() < self.config.skip_tick_prob

    def sleep_human(self, multiplier: float = 1.0, now_ts: Optional[float] = None) -> float:
        raw_delay = max(0.2, self.sample_action_delay() * multiplier)
        delay = self.clamp_delay_to_active_window(raw_delay, now_ts=now_ts)
        if delay <= 0.0:
            return 0.0
        time.sleep(delay)
        self.state.last_action_at = self._now()
        return delay

    def pick_weighted_order(self, items: list[Any]) -> list[Any]:
        """Return a mildly shuffled order while keeping top priority mostly first."""
        out = list(items)
        if len(out) >= 2 and self.rng.random() < 0.25:
            out[0], out[1] = out[1], out[0]
        if len(out) > 2:
            tail = out[2:]
            self.rng.shuffle(tail)
            out[2:] = tail
        return out
