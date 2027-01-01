"""Zero-extra-dependency Colyseus `world-channel` WebSocket client + MessagePack codec.

Implements the exact wire protocol verified in DawnGlass `api-2OfxS1yM.js`:
- Matchmake: POST /matchmake/joinOrCreate/world-channel
- WebSocket: wss://{publicAddress|host}/{processId}/{roomId}?sessionId={sessionId}
- Framing:
  - OpCodes: JOIN_ROOM=10, ERROR=11, LEAVE_ROOM=12, ROOM_DATA=13, ROOM_STATE=14,
             ROOM_STATE_PATCH=15, ROOM_DATA_SCHEMA=16, ROOM_DATA_BYTES=17, PING=18
  - Handshake: server sends [10, len, ...reconnToken, len, ...serializerId], client replies [10]
  - ROOM_DATA: [13] + msgpack_str(type) + msgpack(payload)
- Snapshot applier (`Ur` in `api-2OfxS1yM.js`): supports both full snapshots and incremental
  `patch` (`changes` / `removed` with `baseRevision` / `revision`).
"""
from __future__ import annotations

import asyncio
import json
import math
import random
import struct
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from typing import Any, Callable, Optional

from .wallet_auth import DEFAULT_PROGRESS_HEADER

# Colyseus protocol opcodes (`m` in `api-2OfxS1yM.js` @1900)
OP_JOIN_ROOM = 10
OP_ERROR = 11
OP_LEAVE_ROOM = 12
OP_ROOM_DATA = 13
OP_ROOM_STATE = 14
OP_ROOM_STATE_PATCH = 15
OP_ROOM_DATA_SCHEMA = 16
OP_ROOM_DATA_BYTES = 17
OP_PING = 18


TRANSIENT_GATEWAY_STATUSES = frozenset({502, 503, 504})


class ColyseusCommandError(RuntimeError):
    """Raised when the world-channel server rejects a command (`command.error` / `battle.error`)."""

    def __init__(self, message: str, code: Optional[str] = None, raw: Optional[dict[str, Any]] = None):
        super().__init__(message)
        self.code = code
        self.raw = raw or {}


class ColyseusMatchmakeHttpError(RuntimeError):
    """Raised when Colyseus matchmake returns an HTTP error status."""

    def __init__(self, status: int, body: str = ""):
        super().__init__(f"Colyseus matchmake HTTP {int(status)}: {body}")
        self.status = int(status)
        self.body = body


# ---------------------------------------------------------------------------
# Pure-Python MessagePack Encoder / Decoder (RFC spec + msgpackr compatible)
# ---------------------------------------------------------------------------

def msgpack_encode(value: Any) -> bytes:
    """Encode a Python value (None, bool, int, float, str, bytes, list, dict) to MessagePack."""
    out = bytearray()
    _mp_encode_into(value, out)
    return bytes(out)


def _mp_encode_str(s: str, out: bytearray) -> None:
    b = s.encode("utf-8")
    n = len(b)
    if n < 32:
        out.append(0xA0 | n)
    elif n < 256:
        out.append(0xD9)
        out.append(n)
    elif n < 65536:
        out.append(0xDA)
        out.extend(struct.pack(">H", n))
    else:
        out.append(0xDB)
        out.extend(struct.pack(">I", n))
    out.extend(b)


def _mp_encode_into(value: Any, out: bytearray) -> None:
    if value is None:
        out.append(0xC0)
    elif isinstance(value, bool):
        out.append(0xC3 if value else 0xC2)
    elif isinstance(value, int):
        if 0 <= value < 128:
            out.append(value)
        elif -32 <= value < 0:
            out.append(value & 0xFF)
        elif 0 <= value < 256:
            out.append(0xCC)
            out.append(value)
        elif 0 <= value < 65536:
            out.append(0xCD)
            out.extend(struct.pack(">H", value))
        elif 0 <= value < 2**32:
            out.append(0xCE)
            out.extend(struct.pack(">I", value))
        elif 0 <= value < 2**64:
            out.append(0xCF)
            out.extend(struct.pack(">Q", value))
        elif -128 <= value < 0:
            out.append(0xD0)
            out.extend(struct.pack(">b", value))
        elif -32768 <= value < 0:
            out.append(0xD1)
            out.extend(struct.pack(">h", value))
        elif -(2**31) <= value < 0:
            out.append(0xD2)
            out.extend(struct.pack(">i", value))
        else:
            out.append(0xD3)
            out.extend(struct.pack(">q", value))
    elif isinstance(value, float):
        out.append(0xCB)
        out.extend(struct.pack(">d", value))
    elif isinstance(value, str):
        _mp_encode_str(value, out)
    elif isinstance(value, (bytes, bytearray)):
        n = len(value)
        if n < 256:
            out.append(0xC4)
            out.append(n)
        elif n < 65536:
            out.append(0xC5)
            out.extend(struct.pack(">H", n))
        else:
            out.append(0xC6)
            out.extend(struct.pack(">I", n))
        out.extend(value)
    elif isinstance(value, (list, tuple)):
        n = len(value)
        if n < 16:
            out.append(0x90 | n)
        elif n < 65536:
            out.append(0xDC)
            out.extend(struct.pack(">H", n))
        else:
            out.append(0xDD)
            out.extend(struct.pack(">I", n))
        for item in value:
            _mp_encode_into(item, out)
    elif isinstance(value, dict):
        n = len(value)
        if n < 16:
            out.append(0x80 | n)
        elif n < 65536:
            out.append(0xDE)
            out.extend(struct.pack(">H", n))
        else:
            out.append(0xDF)
            out.extend(struct.pack(">I", n))
        for k, v in value.items():
            _mp_encode_into(k, out)
            _mp_encode_into(v, out)
    else:
        raise TypeError(f"Unsupported type for MessagePack encoding: {type(value)!r}")


def msgpack_decode_at(buf: bytes | bytearray | memoryview, offset: int = 0) -> tuple[Any, int]:
    """Decode one MessagePack value starting at `offset`; return `(value, new_offset)`."""
    if offset >= len(buf):
        raise ValueError("Unexpected end of MessagePack buffer")
    b = buf[offset]
    offset += 1

    # Positive fixint
    if b <= 0x7F:
        return b, offset
    # Fixmap
    if 0x80 <= b <= 0x8F:
        return _mp_decode_map(buf, offset, b & 0x0F)
    # Fixarray
    if 0x90 <= b <= 0x9F:
        return _mp_decode_array(buf, offset, b & 0x0F)
    # Fixstr
    if 0xA0 <= b <= 0xBF:
        n = b & 0x1F
        s = bytes(buf[offset : offset + n]).decode("utf-8", errors="replace")
        return s, offset + n
    # Negative fixint
    if b >= 0xE0:
        return b - 256, offset

    if b == 0xC0:
        return None, offset
    if b == 0xC2:
        return False, offset
    if b == 0xC3:
        return True, offset
    if b == 0xC4:
        n = buf[offset]
        offset += 1
        return bytes(buf[offset : offset + n]), offset + n
    if b == 0xC5:
        (n,) = struct.unpack_from(">H", buf, offset)
        offset += 2
        return bytes(buf[offset : offset + n]), offset + n
    if b == 0xC6:
        (n,) = struct.unpack_from(">I", buf, offset)
        offset += 4
        return bytes(buf[offset : offset + n]), offset + n
    if b == 0xCA:
        (val,) = struct.unpack_from(">f", buf, offset)
        return val, offset + 4
    if b == 0xCB:
        (val,) = struct.unpack_from(">d", buf, offset)
        return val, offset + 8
    if b == 0xCC:
        return buf[offset], offset + 1
    if b == 0xCD:
        (val,) = struct.unpack_from(">H", buf, offset)
        return val, offset + 2
    if b == 0xCE:
        (val,) = struct.unpack_from(">I", buf, offset)
        return val, offset + 4
    if b == 0xCF:
        (val,) = struct.unpack_from(">Q", buf, offset)
        return val, offset + 8
    if b == 0xD0:
        (val,) = struct.unpack_from(">b", buf, offset)
        return val, offset + 1
    if b == 0xD1:
        (val,) = struct.unpack_from(">h", buf, offset)
        return val, offset + 2
    if b == 0xD2:
        (val,) = struct.unpack_from(">i", buf, offset)
        return val, offset + 4
    if b == 0xD3:
        (val,) = struct.unpack_from(">q", buf, offset)
        return val, offset + 8
    if b == 0xD9:
        n = buf[offset]
        offset += 1
        return bytes(buf[offset : offset + n]).decode("utf-8", errors="replace"), offset + n
    if b == 0xDA:
        (n,) = struct.unpack_from(">H", buf, offset)
        offset += 2
        return bytes(buf[offset : offset + n]).decode("utf-8", errors="replace"), offset + n
    if b == 0xDB:
        (n,) = struct.unpack_from(">I", buf, offset)
        offset += 4
        return bytes(buf[offset : offset + n]).decode("utf-8", errors="replace"), offset + n
    if b == 0xDC:
        (n,) = struct.unpack_from(">H", buf, offset)
        return _mp_decode_array(buf, offset + 2, n)
    if b == 0xDD:
        (n,) = struct.unpack_from(">I", buf, offset)
        return _mp_decode_array(buf, offset + 4, n)
    if b == 0xDE:
        (n,) = struct.unpack_from(">H", buf, offset)
        return _mp_decode_map(buf, offset + 2, n)
    if b == 0xDF:
        (n,) = struct.unpack_from(">I", buf, offset)
        return _mp_decode_map(buf, offset + 4, n)
    # Extension types (e.g., msgpackr timestamp/ext) -> skip gracefully
    if b in (0xD4, 0xD5, 0xD6, 0xD7, 0xD8):
        fixed_sizes = {0xD4: 1, 0xD5: 2, 0xD6: 4, 0xD7: 8, 0xD8: 16}
        ext_type = struct.unpack_from(">b", buf, offset)[0]
        offset += 1
        sz = fixed_sizes[b]
        data = bytes(buf[offset : offset + sz])
        return {"_ext_type": ext_type, "_ext_len": sz, "_ext_hex": data.hex()}, offset + sz
    if b in (0xC7, 0xC8, 0xC9):
        if b == 0xC7:
            n = buf[offset]
            offset += 1
        elif b == 0xC8:
            (n,) = struct.unpack_from(">H", buf, offset)
            offset += 2
        else:
            (n,) = struct.unpack_from(">I", buf, offset)
            offset += 4
        ext_type = struct.unpack_from(">b", buf, offset)[0]
        offset += 1
        data = bytes(buf[offset : offset + n])
        return {"_ext_type": ext_type, "_ext_len": n, "_ext_hex": data.hex()}, offset + n

    raise ValueError(f"Unsupported MessagePack byte 0x{b:02x} at offset {offset - 1}")


def _mp_decode_array(buf: bytes | bytearray | memoryview, offset: int, count: int) -> tuple[list[Any], int]:
    res = []
    for _ in range(count):
        val, offset = msgpack_decode_at(buf, offset)
        res.append(val)
    return res, offset


def _mp_decode_map(buf: bytes | bytearray | memoryview, offset: int, count: int) -> tuple[dict[Any, Any], int]:
    res: dict[Any, Any] = {}
    for _ in range(count):
        k, offset = msgpack_decode_at(buf, offset)
        v, offset = msgpack_decode_at(buf, offset)
        res[k] = v
    return res, offset


def msgpack_decode(buf: bytes | bytearray | memoryview) -> Any:
    val, _ = msgpack_decode_at(buf, 0)
    return val


# ---------------------------------------------------------------------------
# Colyseus Frame Helpers
# ---------------------------------------------------------------------------

def encode_room_data_frame(msg_type: str | int, payload: Any = None) -> bytes:
    """Build a Colyseus ROOM_DATA frame: [13] + encoded(msg_type) + msgpack(payload)."""
    out = bytearray([OP_ROOM_DATA])
    if isinstance(msg_type, str):
        _mp_encode_str(msg_type, out)
    else:
        _mp_encode_into(int(msg_type), out)
    if payload is not None:
        _mp_encode_into(payload, out)
    return bytes(out)


def decode_colyseus_frame(data: bytes) -> tuple[int, Any, Any]:
    """Decode an incoming Colyseus binary frame into `(opcode, msg_type_or_code, payload)`."""
    if not data:
        return (-1, None, None)
    op = data[0]
    if op == OP_JOIN_ROOM:
        off = 1
        rlen = data[off]
        off += 1
        reconn = data[off : off + rlen].decode("utf-8", errors="replace")
        off += rlen
        slen = data[off]
        off += 1
        serializer_id = data[off : off + slen].decode("utf-8", errors="replace")
        return (OP_JOIN_ROOM, reconn, serializer_id)
    if op == OP_ERROR:
        code, off = msgpack_decode_at(data, 1)
        msg, _ = msgpack_decode_at(data, off) if off < len(data) else ("", off)
        return (OP_ERROR, code, msg)
    if op == OP_ROOM_DATA:
        msg_type, off = msgpack_decode_at(data, 1)
        payload = msgpack_decode_at(data, off)[0] if off < len(data) else None
        return (OP_ROOM_DATA, msg_type, payload)
    if op == OP_ROOM_DATA_BYTES:
        msg_type, off = msgpack_decode_at(data, 1)
        return (OP_ROOM_DATA_BYTES, msg_type, data[off:])
    return (op, None, data[1:])


# ---------------------------------------------------------------------------
# Snapshot Applier (`Ur` in `api-2OfxS1yM.js`)
# ---------------------------------------------------------------------------

class WorldSnapshotState:
    """Applies full snapshots or incremental patches from `world.snapshot` frames."""

    def __init__(self) -> None:
        self.character: Optional[dict[str, Any]] = None
        self.revision: int = 0
        self.open_battles: list[Any] = []
        self.adventure_entities: list[dict[str, Any]] = []

    def apply(self, msg: dict[str, Any]) -> dict[str, Any]:
        if "snapshot" in msg and msg["snapshot"] is not None:
            snap = msg["snapshot"]
            char = dict(snap.get("character") or {})
            self._normalize_movement(char)
            self.character = char
            self.revision = int(msg.get("revision") or 0)
            self.open_battles = list(snap.get("openBattles") or [])
            self.adventure_entities = list(snap.get("adventureEntities") or [])
            return {
                "character": self.character,
                "openBattles": self.open_battles,
                "adventureEntities": self.adventure_entities,
            }

        patch = msg.get("patch") or {}
        base_rev = int(msg.get("baseRevision") or 0)
        rev = int(msg.get("revision") or 0)
        if (
            not self.character
            or self.character.get("id") != patch.get("characterId")
            or base_rev != self.revision
            or rev != self.revision + 1
        ):
            raise RuntimeError(
                f"World snapshot desync (have rev={self.revision}, got base={base_rev}->{rev}); reconnect required"
            )
        merged = dict(self.character)
        for k, v in (patch.get("changes") or {}).items():
            merged[k] = v
        for k in (patch.get("removed") or []):
            merged.pop(k, None)
        self._normalize_movement(merged)
        self.character = merged
        self.revision = rev
        self.open_battles = list(msg.get("openBattles") or [])
        self.adventure_entities = list(msg.get("adventureEntities") or [])
        return {
            "character": self.character,
            "openBattles": self.open_battles,
            "adventureEntities": self.adventure_entities,
        }

    @staticmethod
    def _normalize_movement(char: dict[str, Any]) -> None:
        rem = char.get("movementRemainingMs")
        if rem is not None:
            rem_ms = max(0, int(rem))
            char["movementRemainingMs"] = rem_ms
            char["movementReadyAt"] = int(time.time() * 1000) + rem_ms if rem_ms > 0 else 0


# ---------------------------------------------------------------------------
# Synchronous Facade over Async Colyseus `world-channel` WebSocket
# ---------------------------------------------------------------------------

class WorldChannelClient:
    """Manages a persistent Colyseus `world-channel` WebSocket connection for a character."""

    USER_AGENT = (
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/158.0.0.0 Safari/537.36"
    )

    def __init__(
        self,
        base_url: str,
        access_token: str,
        character_id: str,
        *,
        progress_version: str = DEFAULT_PROGRESS_HEADER,
        compact_snapshots: bool = False,
        matchmake_fn: Optional[Callable[[str, dict[str, Any]], dict[str, Any]]] = None,
        matchmake_max_retries: int = 2,
        matchmake_retry_base_s: float = 10.0,
        matchmake_retry_max_s: float = 20.0,
        matchmake_retry_jitter_s: float = 2.0,
        sleep_fn: Optional[Callable[[float], None]] = None,
        should_continue_fn: Optional[Callable[[], bool]] = None,
        on_matchmake_retry: Optional[Callable[[int, int, int, float, str], None]] = None,
        on_matchmake_recovered: Optional[Callable[[int, int, int], None]] = None,
    ):
        self.base_url = base_url.rstrip("/")
        self.access_token = access_token
        self.character_id = character_id
        self.progress_version = progress_version
        self.compact_snapshots = compact_snapshots
        self._matchmake_fn = matchmake_fn
        self._matchmake_max_retries = max(0, int(matchmake_max_retries))
        self._matchmake_retry_base_s = max(0.0, float(matchmake_retry_base_s))
        self._matchmake_retry_max_s = max(self._matchmake_retry_base_s, float(matchmake_retry_max_s))
        self._matchmake_retry_jitter_s = max(0.0, float(matchmake_retry_jitter_s))
        self._sleep_fn = sleep_fn
        self._should_continue_fn = should_continue_fn
        self._on_matchmake_retry = on_matchmake_retry
        self._on_matchmake_recovered = on_matchmake_recovered

        self.snapshot_state = WorldSnapshotState()
        self.latest_encounters: dict[str, list[dict[str, Any]]] = {}
        self.latest_resources: dict[str, dict[str, Any]] = {}
        self.latest_battle: Optional[dict[str, Any]] = None
        self.reconnection_token: Optional[str] = None

        self._loop: Optional[asyncio.AbstractEventLoop] = None
        self._loop_thread: Optional[threading.Thread] = None
        self._ws: Any = None
        self._reader_task: Optional[asyncio.Task] = None
        self._pending_world: dict[str, asyncio.Future] = {}
        self._pending_battle: dict[str, asyncio.Future] = {}
        self._connected: bool = False

    def _ensure_loop(self) -> asyncio.AbstractEventLoop:
        if self._loop is not None and not self._loop.is_closed() and self._loop_thread and self._loop_thread.is_alive():
            return self._loop
        loop = asyncio.new_event_loop()
        ready = threading.Event()

        def _runner() -> None:
            asyncio.set_event_loop(loop)
            ready.set()
            loop.run_forever()

        t = threading.Thread(target=_runner, name=f"dg-colyseus-{self.character_id[:8]}", daemon=True)
        t.start()
        ready.wait(timeout=5.0)
        self._loop = loop
        self._loop_thread = t
        return loop

    def _run_coro(self, coro: Any, timeout: float) -> Any:
        loop = self._ensure_loop()
        fut = asyncio.run_coroutine_threadsafe(coro, loop)
        try:
            return fut.result(timeout=timeout)
        except Exception:
            fut.cancel()
            raise

    def _do_matchmake_once(self, payload: dict[str, Any]) -> dict[str, Any]:
        if self._matchmake_fn is not None:
            return self._matchmake_fn("/matchmake/joinOrCreate/world-channel", payload)

        url = f"{self.base_url}/matchmake/joinOrCreate/world-channel"
        req = urllib.request.Request(
            url=url,
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "User-Agent": self.USER_AGENT,
                "Accept": "application/json",
                "Accept-Language": "en-US,en;q=0.9",
                "Content-Type": "application/json",
                "Origin": self.base_url,
                "Referer": f"{self.base_url}/",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            err_body = e.read().decode("utf-8", errors="ignore")[:300]
            try:
                e.close()
            except Exception:
                pass
            raise ColyseusMatchmakeHttpError(e.code, err_body) from e

    def _do_matchmake(self) -> dict[str, Any]:
        payload = {
            "accessToken": self.access_token,
            "characterId": self.character_id,
            "presenceDeltas": True,
            "sharedWorld": True,
            "compactSnapshots": self.compact_snapshots,
            "progressVersion": self.progress_version,
            "nearbyPresence": True,
        }
        max_retries = self._matchmake_max_retries
        last_transient_status: Optional[int] = None
        for attempt in range(max_retries + 1):
            err_obj: ColyseusMatchmakeHttpError
            raw_exc: Exception
            try:
                seat = self._do_matchmake_once(payload)
                if attempt > 0 and self._on_matchmake_recovered is not None:
                    try:
                        self._on_matchmake_recovered(attempt, max_retries, int(last_transient_status or 0))
                    except Exception:
                        pass
                return seat
            except urllib.error.HTTPError as e:
                err_body = e.read().decode("utf-8", errors="ignore")[:300]
                try:
                    e.close()
                except Exception:
                    pass
                err_obj = ColyseusMatchmakeHttpError(e.code, err_body)
                status = err_obj.status
                raw_exc = e
            except ColyseusMatchmakeHttpError as e:
                err_obj = e
                err_body = e.body
                status = e.status
                raw_exc = e

            if status not in TRANSIENT_GATEWAY_STATUSES or attempt >= max_retries:
                if raw_exc is err_obj:
                    raise err_obj
                raise err_obj from raw_exc

            if self._should_continue_fn is not None and not self._should_continue_fn():
                if raw_exc is err_obj:
                    raise err_obj
                raise err_obj from raw_exc

            last_transient_status = status
            base_s = min(self._matchmake_retry_max_s, self._matchmake_retry_base_s * (1.5 ** attempt))
            jitter_s = random.uniform(0.0, self._matchmake_retry_jitter_s) if self._matchmake_retry_jitter_s > 0 else 0.0
            wait_s = min(self._matchmake_retry_max_s, base_s + jitter_s)
            if self._on_matchmake_retry is not None:
                try:
                    self._on_matchmake_retry(attempt + 1, max_retries, status, wait_s, err_body)
                except Exception:
                    pass
            if wait_s > 0:
                (self._sleep_fn or time.sleep)(wait_s)
            if self._should_continue_fn is not None and not self._should_continue_fn():
                if raw_exc is err_obj:
                    raise err_obj
                raise err_obj from raw_exc
        raise RuntimeError("Colyseus matchmake exhausted retries")

    def _build_ws_url(self, seat: dict[str, Any]) -> str:
        # Colyseus seat reservation can be flat or nested under "room"
        room = seat.get("room") if isinstance(seat.get("room"), dict) else seat
        room_id = room.get("roomId") or seat.get("roomId")
        process_id = room.get("processId") or seat.get("processId")
        session_id = seat.get("sessionId")
        public_addr = room.get("publicAddress") or seat.get("publicAddress")
        if not (room_id and process_id and session_id):
            raise RuntimeError(f"Invalid Colyseus seat reservation: missing roomId/processId/sessionId")

        parsed = urllib.parse.urlparse(self.base_url)
        ws_scheme = "wss" if parsed.scheme == "https" else "ws"
        host = public_addr if public_addr else parsed.netloc
        qs = urllib.parse.urlencode({"sessionId": session_id})
        return f"{ws_scheme}://{host}/{process_id}/{room_id}?{qs}"

    @property
    def is_connected(self) -> bool:
        return (
            self._connected
            and self._ws is not None
            and self._loop is not None
            and not self._loop.is_closed()
            and self._loop_thread is not None
            and self._loop_thread.is_alive()
        )

    def connect(self, timeout: float = 15.0) -> None:
        """Reserve a seat (with bounded 502/503/504 gateway retry) and complete Colyseus JOIN_ROOM handshake."""
        seat = self._do_matchmake()
        self._run_coro(self._async_connect(timeout=timeout, seat=seat), timeout=timeout + 5.0)

    async def _async_connect(self, timeout: float = 15.0, seat: Optional[dict[str, Any]] = None) -> None:
        import websockets

        await self._async_close()
        if seat is None:
            seat = self._do_matchmake()
        ws_url = self._build_ws_url(seat)
        headers = {
            "User-Agent": self.USER_AGENT,
            "Accept-Language": "en-US,en;q=0.9",
            "Origin": self.base_url,
        }
        try:
            ws = await asyncio.wait_for(
                websockets.connect(
                    ws_url,
                    additional_headers=headers,
                    max_size=16 * 1024 * 1024,
                    ping_interval=20,
                    ping_timeout=20,
                ),
                timeout=timeout,
            )
        except TypeError:
            # Older websockets versions use extra_headers
            ws = await asyncio.wait_for(
                websockets.connect(
                    ws_url,
                    extra_headers=headers,
                    max_size=16 * 1024 * 1024,
                    ping_interval=20,
                    ping_timeout=20,
                ),
                timeout=timeout,
            )

        self._ws = ws
        # Wait for JOIN_ROOM frame from server
        deadline = time.monotonic() + timeout
        joined = False
        while time.monotonic() < deadline:
            rem = max(0.1, deadline - time.monotonic())
            raw = await asyncio.wait_for(ws.recv(), timeout=rem)
            if isinstance(raw, str):
                continue
            op, a, b = decode_colyseus_frame(raw)
            if op == OP_JOIN_ROOM:
                room = seat.get("room") if isinstance(seat.get("room"), dict) else seat
                self.reconnection_token = f"{room.get('roomId') or seat.get('roomId')}:{a}"
                await ws.send(bytes([OP_JOIN_ROOM]))
                joined = True
                break
            if op == OP_ERROR:
                await ws.close()
                raise ColyseusCommandError(f"Colyseus join error ({a}): {b}", code=str(a))
        if not joined:
            await ws.close()
            raise TimeoutError("Timed out waiting for Colyseus JOIN_ROOM frame")

        self._connected = True
        self._reader_task = asyncio.ensure_future(self._reader_loop())

    async def _reader_loop(self) -> None:
        ws = self._ws
        try:
            while self._connected and ws is not None:
                raw = await ws.recv()
                if isinstance(raw, str):
                    continue
                op, msg_type, payload = decode_colyseus_frame(raw)
                if op == OP_ROOM_DATA:
                    self._handle_room_data(msg_type, payload)
                elif op == OP_PING:
                    continue
                elif op == OP_LEAVE_ROOM:
                    break
                elif op == OP_ERROR:
                    self._fail_all_pending(
                        ColyseusCommandError(f"Colyseus room error ({msg_type}): {payload}", code=str(msg_type))
                    )
        except asyncio.CancelledError:
            pass
        except Exception as exc:
            self._fail_all_pending(RuntimeError(f"World connection closed: {exc}"))
        finally:
            self._connected = False
            self._fail_all_pending(RuntimeError("World connection ended"))

    def _handle_room_data(self, msg_type: Any, payload: Any) -> None:
        if not isinstance(payload, dict):
            return
        if msg_type == "world.snapshot":
            req_id = payload.get("requestId")
            try:
                snap = self.snapshot_state.apply(payload)
            except Exception as exc:
                if req_id and req_id in self._pending_world:
                    fut = self._pending_world.pop(req_id)
                    if not fut.done():
                        fut.set_exception(exc)
                return
            if req_id and req_id in self._pending_world:
                fut = self._pending_world.pop(req_id)
                if not fut.done():
                    fut.set_result(snap)
        elif msg_type == "command.error":
            req_id = payload.get("requestId")
            err = ColyseusCommandError(
                str(payload.get("message") or "The world command was rejected."),
                code=payload.get("code"),
                raw=payload,
            )
            if req_id and req_id in self._pending_world:
                fut = self._pending_world.pop(req_id)
                if not fut.done():
                    fut.set_exception(err)
        elif msg_type == "battle.snapshot":
            battle = payload.get("battle")
            if isinstance(battle, dict):
                self.latest_battle = battle
            req_id = payload.get("requestId")
            if req_id and req_id in self._pending_battle:
                fut = self._pending_battle.pop(req_id)
                if not fut.done():
                    fut.set_result(battle)
        elif msg_type == "battle.error":
            req_id = payload.get("requestId")
            err = ColyseusCommandError(
                str(payload.get("message") or "The battle command was rejected."),
                code=payload.get("code"),
                raw=payload,
            )
            if req_id and req_id in self._pending_battle:
                fut = self._pending_battle.pop(req_id)
                if not fut.done():
                    fut.set_exception(err)
        elif msg_type == "world.encounters":
            mid = payload.get("mapId")
            if mid:
                self.latest_encounters[str(mid)] = list(payload.get("encounters") or [])
        elif msg_type == "world.resources":
            mid = payload.get("mapId")
            if mid:
                self.latest_resources[str(mid)] = dict(payload.get("nodeReadyAt") or {})

    def _fail_all_pending(self, exc: Exception) -> None:
        for d in (self._pending_world, self._pending_battle):
            for fut in list(d.values()):
                if not fut.done():
                    fut.set_exception(exc)
            d.clear()

    def send_world_command(self, command: dict[str, Any], timeout: float = 12.0) -> dict[str, Any]:
        """Send `world.command` and await the correlated `world.snapshot` (auto-connects if needed)."""
        if not self.is_connected:
            self.connect(timeout=max(timeout, 15.0))
        return self._run_coro(
            self._async_send_command("world.command", command, self._pending_world, timeout),
            timeout=timeout + 3.0,
        )

    def send_battle_command(self, command: dict[str, Any], timeout: float = 12.0) -> dict[str, Any]:
        """Send `battle.command` and await the correlated `battle.snapshot`."""
        if not self.is_connected:
            self.connect(timeout=max(timeout, 15.0))
        return self._run_coro(
            self._async_send_command("battle.command", command, self._pending_battle, timeout),
            timeout=timeout + 3.0,
        )

    async def _async_send_command(
        self,
        msg_type: str,
        command: dict[str, Any],
        pending: dict[str, asyncio.Future],
        timeout: float,
    ) -> dict[str, Any]:
        if not self.is_connected or self._ws is None:
            raise RuntimeError("WorldChannelClient is not connected")
        req_id = str(uuid.uuid4())
        loop = asyncio.get_running_loop()
        fut: asyncio.Future = loop.create_future()
        pending[req_id] = fut
        frame = encode_room_data_frame(msg_type, {"requestId": req_id, "command": command})
        try:
            await self._ws.send(frame)
            return await asyncio.wait_for(fut, timeout=timeout)
        except Exception:
            pending.pop(req_id, None)
            raise

    def close(self) -> None:
        loop = self._loop
        thread = self._loop_thread
        if loop and not loop.is_closed():
            if thread and thread.is_alive():
                try:
                    fut = asyncio.run_coroutine_threadsafe(self._async_close(), loop)
                    fut.result(timeout=5.0)
                except Exception:
                    pass
                try:
                    loop.call_soon_threadsafe(loop.stop)
                except Exception:
                    pass
                thread.join(timeout=3.0)
            else:
                try:
                    loop.run_until_complete(self._async_close())
                except Exception:
                    pass
            try:
                if not loop.is_running():
                    loop.close()
            except Exception:
                pass
        self._loop = None
        self._loop_thread = None

    async def _async_close(self) -> None:
        self._connected = False
        if self._reader_task is not None:
            self._reader_task.cancel()
            try:
                await self._reader_task
            except Exception:
                pass
            self._reader_task = None
        if self._ws is not None:
            try:
                await self._ws.send(bytes([OP_LEAVE_ROOM]))
            except Exception:
                pass
            try:
                await self._ws.close()
            except Exception:
                pass
            self._ws = None
        self._fail_all_pending(RuntimeError("World connection closed"))
