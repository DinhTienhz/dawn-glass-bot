"""Headed Chrome (DISPLAY :78) wallet-registration UI helper & background watcher.

Safety & Phase-1 guarantees:
- Dedicated Chrome profile & CDP port (9225), STRICTLY isolated from x-browser.service (9223) and ScrapCage.
- Private key (`wallet.key`) NEVER enters browser JavaScript memory; signing runs exclusively in Python
  over CDP `Runtime.addBinding` after strict `validate_dawnglass_siwe()` verification.
- ONLY supports off-chain SIWE (`personal_sign` / text-only SIWE `eth_sign`) on Ink Mainnet (57073).
- Refuses all on-chain transactions, approvals, and typed-data signing.
- NEVER logs or prints private keys, signatures, access tokens, or Turnstile tokens.
- NEVER attempts to bypass Cloudflare Turnstile; stops at the Turnstile screen so the owner can complete it
  once over noVNC, then watches CDP to finish SIWE #2 and persist the 0600 session file.
"""
from __future__ import annotations

import asyncio
import base64
import datetime
import json
import os
import signal
import socket
import subprocess
import time
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Optional

from .client import update_account_metadata
from .config import BotConfig
from .humanize import ProcessLock
from .logger import EventLogger, StateStore
from .wallet_auth import (
    EXPECTED_CHAIN_ID,
    EXPECTED_DOMAIN,
    EXPECTED_URI,
    WalletSIWEAuthenticator,
    derive_address,
    load_private_key_secure,
    save_session_token,
    sign_eip191_message,
    to_checksum_address,
    validate_dawnglass_siwe,
)

BRIDGE_BINDING_NAME = "__dgWalletBridge"
RESERVED_CDP_PORTS = frozenset({9223})


def _assert_safe_browser_target(cdp_port: int, profile_dir: Path) -> None:
    if cdp_port in RESERVED_CDP_PORTS:
        raise ValueError(f"Refusing reserved CDP port {cdp_port} (x-browser.service)")
    prof_str = str(profile_dir).lower()
    if "x-browser" in prof_str or "scrapcage" in prof_str:
        raise ValueError(f"Refusing protected Chrome profile path: {profile_dir}")


def decode_eth_message_text(raw_msg: Any) -> str:
    """Decode EIP-1193 personal_sign message (0x-prefixed UTF-8 hex or plain UTF-8 string)."""
    if not isinstance(raw_msg, str) or not raw_msg:
        raise ValueError("Missing or empty message for personal_sign")
    if raw_msg.startswith(("0x", "0X")):
        hex_part = raw_msg[2:]
        if len(hex_part) % 2 != 0:
            raise ValueError("Invalid odd-length hex message")
        try:
            return bytes.fromhex(hex_part).decode("utf-8")
        except Exception as exc:
            raise ValueError("Message hex is not valid UTF-8 SIWE text") from exc
    return raw_msg


class SIWEProviderBridge:
    """Strict EIP-1193 JSON-RPC handler backed by a 0600 local key file (off-chain SIWE only)."""

    def __init__(
        self,
        key_path: Path,
        expected_address: str,
        *,
        expected_domain: str = EXPECTED_DOMAIN,
        expected_uri: str = EXPECTED_URI,
        expected_chain_id: int = EXPECTED_CHAIN_ID,
        logger: Optional[EventLogger] = None,
    ):
        self.key_path = key_path
        self.expected_domain = expected_domain
        self.expected_uri = expected_uri.rstrip("/")
        self.expected_chain_id = int(expected_chain_id)
        self.logger = logger

        # Verify key file permissions & derived address once at initialization; do NOT retain private key in RAM.
        priv_key = load_private_key_secure(self.key_path)
        derived = derive_address(priv_key)
        del priv_key
        expected_cs = to_checksum_address(expected_address)
        if derived.lower() != expected_cs.lower():
            raise ValueError(f"Wallet key derives {derived}, expected {expected_cs}")
        self.wallet_address = derived
        self.chain_hex = hex(self.expected_chain_id)  # "0xdef1"
        self.sign_count = 0

    def _parse_chain_id(self, raw: Any) -> int:
        if isinstance(raw, int):
            return raw
        if isinstance(raw, str):
            s = raw.strip()
            return int(s, 16) if s.lower().startswith("0x") else int(s)
        raise ValueError(f"Invalid chainId value: {raw!r}")

    def _extract_sign_args(self, method: str, params: list[Any]) -> tuple[str, Optional[str]]:
        if not isinstance(params, list) or not params:
            raise ValueError(f"{method} requires params")
        if method == "personal_sign":
            # Standard EIP-1193 personal_sign: [data, address]
            if len(params) == 1:
                return str(params[0]), None
            p0, p1 = str(params[0]), str(params[1])
            if p0.lower() == self.wallet_address.lower() and p1.lower() != self.wallet_address.lower():
                # Tolerate inverted [address, data] callers
                return p1, p0
            return p0, p1
        # eth_sign standard: [address, data]
        if len(params) < 2:
            raise ValueError("eth_sign requires [address, message]")
        return str(params[1]), str(params[0])

    def handle_rpc(
        self,
        method: str,
        params: Optional[list[Any]] = None,
        *,
        now_utc: Optional[datetime.datetime] = None,
    ) -> Any:
        args = params if isinstance(params, list) else []

        if method in ("eth_requestAccounts", "eth_accounts"):
            return [self.wallet_address]
        if method == "eth_chainId":
            return self.chain_hex
        if method == "net_version":
            return str(self.expected_chain_id)
        if method in ("wallet_switchEthereumChain", "wallet_addEthereumChain"):
            if args and isinstance(args[0], dict) and "chainId" in args[0]:
                req_chain = self._parse_chain_id(args[0]["chainId"])
                if req_chain != self.expected_chain_id:
                    raise PermissionError(
                        f"Refused chain switch to {req_chain}; only Ink Mainnet ({self.expected_chain_id}) allowed"
                    )
            return None
        if method == "wallet_requestPermissions":
            return [{"parentCapability": "eth_accounts"}]

        if method in ("personal_sign", "eth_sign"):
            raw_msg, req_addr = self._extract_sign_args(method, args)
            if req_addr is not None and req_addr.lower() != self.wallet_address.lower():
                raise PermissionError(f"Requested signer {req_addr} does not match configured wallet")
            text = decode_eth_message_text(raw_msg)
            parsed = validate_dawnglass_siwe(
                canonical_message=text,
                expected_address=self.wallet_address,
                expected_domain=self.expected_domain,
                expected_uri=self.expected_uri,
                expected_chain_id=self.expected_chain_id,
                now_utc=now_utc,
            )
            priv_key = load_private_key_secure(self.key_path)
            try:
                sig = sign_eip191_message(priv_key, text)
            finally:
                del priv_key
            self.sign_count += 1
            if self.logger:
                self.logger.emit(
                    "wallet_provider_siwe_signed",
                    method=method,
                    wallet_address=self.wallet_address,
                    chain_id=parsed.chain_id,
                    statement=parsed.statement,
                    nonce_prefix=parsed.nonce[:8],
                    sign_count=self.sign_count,
                )
            return sig

        if self.logger:
            self.logger.emit("wallet_provider_rpc_refused", level="WARN", method=method)
        raise PermissionError(f"Refused unsupported or non-SIWE RPC method: {method}")


def build_eip1193_provider_script(wallet_address: str, chain_id: int = EXPECTED_CHAIN_ID) -> str:
    """Return page-injectable EIP-1193 + EIP-6963 provider JS (contains NO private key)."""
    addr_js = json.dumps(to_checksum_address(wallet_address))
    chain_hex_js = json.dumps(hex(int(chain_id)))
    chain_dec_js = json.dumps(str(int(chain_id)))
    binding_js = json.dumps(BRIDGE_BINDING_NAME)
    return f"""(() => {{
  const ADDR = {addr_js};
  const CHAIN_HEX = {chain_hex_js};
  const CHAIN_DEC = {chain_dec_js};
  const BINDING = {binding_js};

  if (!window.__dgWalletPending) {{
    window.__dgWalletPending = new Map();
    window.__dgWalletNextId = 1;
    window.__dgWalletResolve = (id, ok, payload) => {{
      const entry = window.__dgWalletPending.get(id);
      if (!entry) return;
      window.__dgWalletPending.delete(id);
      if (ok) {{
        entry.resolve(payload);
      }} else {{
        const msg = (payload && payload.message) ? String(payload.message) : String(payload || 'Wallet request failed');
        const err = Object.assign(new Error(msg), {{ code: (payload && payload.code) || 4001 }});
        entry.reject(err);
      }}
    }};
  }}

  function callPythonBridge(method, params) {{
    const fn = window[BINDING];
    if (typeof fn !== 'function') {{
      return Promise.reject(Object.assign(new Error('Wallet signer bridge not attached'), {{ code: 4900 }}));
    }}
    const id = window.__dgWalletNextId++;
    return new Promise((resolve, reject) => {{
      const timer = setTimeout(() => {{
        window.__dgWalletPending.delete(id);
        reject(Object.assign(new Error('Wallet signer bridge timeout'), {{ code: -32603 }}));
      }}, 25000);
      window.__dgWalletPending.set(id, {{
        resolve: (v) => {{ clearTimeout(timer); resolve(v); }},
        reject: (e) => {{ clearTimeout(timer); reject(e); }},
      }});
      try {{
        fn(JSON.stringify({{ id, method, params: params || [] }}));
      }} catch (err) {{
        clearTimeout(timer);
        window.__dgWalletPending.delete(id);
        reject(err);
      }}
    }});
  }}

  if (window.__dgProviderInstalled && window.__dgProvider) {{
    if (typeof window.__dgAnnounceProvider === 'function') window.__dgAnnounceProvider();
    return 'provider_already_ready:' + ADDR;
  }}

  const listeners = {{}};
  const provider = {{
    isMetaMask: true,
    selectedAddress: ADDR,
    chainId: CHAIN_HEX,
    on(event, fn) {{
      (listeners[event] = listeners[event] || []).push(fn);
      return provider;
    }},
    addListener(event, fn) {{
      return provider.on(event, fn);
    }},
    removeListener(event, fn) {{
      if (listeners[event]) listeners[event] = listeners[event].filter((x) => x !== fn);
      return provider;
    }},
    off(event, fn) {{
      return provider.removeListener(event, fn);
    }},
    enable() {{
      return provider.request({{ method: 'eth_requestAccounts' }});
    }},
    async request(arg) {{
      const method = arg && arg.method;
      const params = (arg && arg.params) || [];
      if (method === 'eth_requestAccounts' || method === 'eth_accounts') return [ADDR];
      if (method === 'eth_chainId') return CHAIN_HEX;
      if (method === 'net_version') return CHAIN_DEC;
      if (method === 'wallet_switchEthereumChain' || method === 'wallet_addEthereumChain') {{
        const reqChain = params[0] && params[0].chainId;
        if (reqChain && String(reqChain).toLowerCase() !== CHAIN_HEX.toLowerCase()) {{
          throw Object.assign(new Error('Unsupported chainId ' + reqChain), {{ code: 4902 }});
        }}
        return null;
      }}
      if (method === 'wallet_requestPermissions') {{
        return [{{ parentCapability: 'eth_accounts' }}];
      }}
      if (method === 'personal_sign' || method === 'eth_sign') {{
        return await callPythonBridge(method, params);
      }}
      throw Object.assign(new Error('Unsupported RPC method (SIWE auth only): ' + method), {{ code: 4200 }});
    }},
  }};

  const info = Object.freeze({{
    uuid: '8f2c1d11-5d40-4e2e-9a31-0b6b7c3f1e2a',
    name: 'MetaMask',
    icon: 'data:image/svg+xml,<svg xmlns="http://www.w3.org/2000/svg" width="32" height="32"><rect width="32" height="32" rx="6" fill="%23f6851b"/></svg>',
    rdns: 'io.metamask',
  }});
  const detail = Object.freeze({{ info, provider }});
  const announce = () => {{
    window.dispatchEvent(new CustomEvent('eip6963:announceProvider', {{ detail }}));
  }};

  window.addEventListener('eip6963:requestProvider', announce);
  window.ethereum = provider;
  window.__dgProvider = provider;
  window.__dgAnnounceProvider = announce;
  window.__dgProviderInstalled = true;
  announce();
  window.dispatchEvent(new Event('ethereum#initialized'));
  return 'provider_ready:' + ADDR;
}})()"""


def _cmdline_matches_bot_chrome(raw_cmdline: bytes, cdp_port: int, profile_dir: Path) -> bool:
    """Return True iff raw /proc/<pid>/cmdline belongs to THIS bot's main Chrome browser process."""
    if not raw_cmdline:
        return False
    # Chrome may rewrite argv with spaces inside a single NUL-delimited string
    joined = raw_cmdline.replace(b"\x00", b" ").decode("utf-8", errors="ignore")
    tokens = joined.split()
    if "--remote-debugging-port=9223" in tokens or "x-browser" in joined.lower():
        return False
    if any(t.startswith("--type=") for t in tokens):
        return False
    port_flag = f"--remote-debugging-port={cdp_port}"
    prof_flag = f"--user-data-dir={profile_dir}"
    return port_flag in tokens and prof_flag in tokens


def find_bot_chrome_pids(cdp_port: int, profile_dir: Path) -> list[int]:
    """Find main browser PIDs strictly matching THIS bot's Chrome (port & profile_dir)."""
    _assert_safe_browser_target(cdp_port, profile_dir)
    matched: list[int] = []
    my_uid = os.getuid()
    proc_root = Path("/proc")
    if not proc_root.exists():
        return matched
    for entry in proc_root.iterdir():
        if not entry.name.isdigit():
            continue
        pid = int(entry.name)
        try:
            if entry.stat().st_uid != my_uid:
                continue
            raw = (entry / "cmdline").read_bytes()
        except OSError:
            continue
        if _cmdline_matches_bot_chrome(raw, cdp_port, profile_dir):
            matched.append(pid)
    return matched


def kill_bot_chrome(cdp_port: int, profile_dir: Path, logger: Optional[EventLogger] = None) -> list[int]:
    """Terminate ONLY Chrome browser processes matching this bot's port & profile (never 9223)."""
    pids = find_bot_chrome_pids(cdp_port, profile_dir)
    for pid in pids:
        try:
            os.kill(pid, signal.SIGTERM)
        except OSError:
            pass
    deadline = time.time() + 4.0
    while time.time() < deadline:
        alive = [p for p in pids if Path(f"/proc/{p}").exists()]
        if not alive:
            break
        time.sleep(0.2)
    for pid in pids:
        if Path(f"/proc/{pid}").exists():
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
    if pids and logger:
        logger.emit("headed_chrome_stopped", port=cdp_port, pids=pids)
    return pids


def build_headed_chrome_cmd(config: BotConfig) -> list[str]:
    """Build headed Chrome command line for DISPLAY :78 (no --headless, anti-automation flags)."""
    _assert_safe_browser_target(config.cdp_port, config.chrome_profile_dir)
    return [
        config.chrome_binary,
        "--ozone-platform=x11",
        f"--user-data-dir={config.chrome_profile_dir}",
        "--password-store=basic",
        f"--remote-debugging-port={config.cdp_port}",
        "--remote-debugging-address=127.0.0.1",
        "--disable-blink-features=AutomationControlled",
        "--disable-dev-shm-usage",
        "--disable-extensions",
        "--no-first-run",
        "--no-default-browser-check",
        "--window-size=1280,900",
        "--window-position=0,0",
        "--use-gl=angle",
        "--use-angle=swiftshader",
        "--enable-unsafe-swiftshader",
        "--ignore-gpu-blocklist",
        "--disable-gpu-sandbox",
        "about:blank",
    ]


class HeadedChromeManager:
    """Launches & discovers dedicated headed Chrome on DISPLAY :78 (CDP port 9225)."""

    def __init__(self, config: BotConfig, logger: EventLogger):
        _assert_safe_browser_target(config.cdp_port, config.chrome_profile_dir)
        self.config = config
        self.logger = logger
        self.chrome_pid: Optional[int] = None

    def is_cdp_open(self) -> bool:
        s = socket.socket()
        try:
            s.settimeout(0.5)
            s.connect(("127.0.0.1", self.config.cdp_port))
            return True
        except OSError:
            return False
        finally:
            s.close()

    def list_page_targets(self) -> list[dict[str, Any]]:
        with urllib.request.urlopen(
            f"http://127.0.0.1:{self.config.cdp_port}/json/list", timeout=2.0
        ) as resp:
            tabs = json.loads(resp.read().decode("utf-8"))
        return [t for t in tabs if t.get("type") == "page" and t.get("webSocketDebuggerUrl")]

    def pick_target(self) -> dict[str, Any]:
        pages = self.list_page_targets()
        if not pages:
            raise RuntimeError(f"No page targets available on CDP port {self.config.cdp_port}")
        for t in pages:
            if "dawnglass.online" in (t.get("url") or ""):
                return t
        return pages[0]

    def ensure_started(self, *, restart: bool = False) -> dict[str, Any]:
        self.config.chrome_profile_dir.mkdir(parents=True, exist_ok=True)
        if restart:
            kill_bot_chrome(self.config.cdp_port, self.config.chrome_profile_dir, self.logger)
            time.sleep(0.5)

        if not self.is_cdp_open():
            cmd = build_headed_chrome_cmd(self.config)
            env = dict(os.environ)
            env["DISPLAY"] = self.config.headed_display
            env.pop("WAYLAND_DISPLAY", None)
            proc = subprocess.Popen(
                cmd,
                env=env,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
            self.chrome_pid = proc.pid
            self.logger.emit(
                "headed_chrome_started",
                port=self.config.cdp_port,
                display=self.config.headed_display,
                pid=proc.pid,
                profile_dir=str(self.config.chrome_profile_dir),
            )
        else:
            pids = find_bot_chrome_pids(self.config.cdp_port, self.config.chrome_profile_dir)
            self.chrome_pid = pids[0] if pids else None

        for _ in range(60):
            try:
                target = self.pick_target()
                if not self.chrome_pid:
                    pids = find_bot_chrome_pids(self.config.cdp_port, self.config.chrome_profile_dir)
                    self.chrome_pid = pids[0] if pids else None
                return target
            except Exception:
                time.sleep(0.25)
        raise RuntimeError(f"Timed out waiting for headed Chrome CDP on port {self.config.cdp_port}")

    def stop(self) -> list[int]:
        return kill_bot_chrome(self.config.cdp_port, self.config.chrome_profile_dir, self.logger)


class AsyncCDPSession:
    """Async CDP WebSocket session with concurrent Runtime.bindingCalled dispatch."""

    def __init__(self, ws: Any, bridge: SIWEProviderBridge, logger: Optional[EventLogger] = None):
        self.ws = ws
        self.bridge = bridge
        self.logger = logger
        self._msg_id = 0
        self._pending: dict[int, asyncio.Future] = {}
        self._reader_task: Optional[asyncio.Task] = None
        self._bg_tasks: set[asyncio.Task] = set()

    async def start(self) -> None:
        self._reader_task = asyncio.create_task(self._reader_loop())

    async def close(self) -> None:
        if self._reader_task is not None:
            self._reader_task.cancel()
            try:
                await self._reader_task
            except (asyncio.CancelledError, Exception):
                pass
            self._reader_task = None
        for t in list(self._bg_tasks):
            t.cancel()
        self._bg_tasks.clear()

    async def _reader_loop(self) -> None:
        try:
            while True:
                raw_text = await self.ws.recv()
                msg = json.loads(raw_text)
                if "id" in msg:
                    fut = self._pending.pop(int(msg["id"]), None)
                    if fut and not fut.done():
                        if "error" in msg:
                            fut.set_exception(RuntimeError(f"CDP error: {msg['error']}"))
                        else:
                            fut.set_result(msg.get("result", {}))
                elif msg.get("method") == "Runtime.bindingCalled":
                    params = msg.get("params") or {}
                    if params.get("name") == BRIDGE_BINDING_NAME:
                        task = asyncio.create_task(self._handle_binding(str(params.get("payload", ""))))
                        self._bg_tasks.add(task)
                        task.add_done_callback(self._bg_tasks.discard)
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            for fut in list(self._pending.values()):
                if not fut.done():
                    fut.set_exception(exc)
            self._pending.clear()

    async def _handle_binding(self, payload_str: str) -> None:
        req_id = None
        try:
            req = json.loads(payload_str)
            req_id = req.get("id")
            method = str(req.get("method", ""))
            params = req.get("params") or []
            result = self.bridge.handle_rpc(method, params)
            expr = f"window.__dgWalletResolve({json.dumps(req_id)}, true, {json.dumps(result)})"
            await self.call("Runtime.evaluate", {"expression": expr})
        except Exception as exc:
            if self.logger:
                self.logger.emit("wallet_bridge_error", level="WARN", error=str(exc))
            if req_id is not None:
                err_payload = {"code": 4001, "message": str(exc)}
                expr = f"window.__dgWalletResolve({json.dumps(req_id)}, false, {json.dumps(err_payload)})"
                try:
                    await self.call("Runtime.evaluate", {"expression": expr})
                except Exception:
                    pass

    async def call(self, method: str, params: Optional[dict[str, Any]] = None, timeout: float = 15.0) -> dict[str, Any]:
        self._msg_id += 1
        mid = self._msg_id
        loop = asyncio.get_running_loop()
        fut: asyncio.Future = loop.create_future()
        self._pending[mid] = fut
        await self.ws.send(json.dumps({"id": mid, "method": method, "params": params or {}}))
        try:
            return await asyncio.wait_for(fut, timeout=timeout)
        finally:
            self._pending.pop(mid, None)

    async def eval_value(self, expression: str, *, await_promise: bool = False, timeout: float = 15.0) -> Any:
        res = await self.call(
            "Runtime.evaluate",
            {
                "expression": expression,
                "returnByValue": True,
                "awaitPromise": await_promise,
            },
            timeout=timeout,
        )
        if res.get("exceptionDetails"):
            raise RuntimeError(f"JS evaluation error: {res['exceptionDetails']}")
        return (res.get("result") or {}).get("value")


UI_STATE_JS = """(() => {
  const hasToken = Boolean(sessionStorage.getItem('vestigia.accessToken'));
  const choices = document.querySelector('.ink-choices');
  const heading = choices ? (choices.querySelector('h3')?.innerText || '').trim() : '';
  const allBtns = [...document.querySelectorAll('button')];
  const hasSignInWithWallet = Boolean(
    document.querySelector('button.ink-login') ||
    allBtns.find(b => /sign in with wallet/i.test(b.innerText || ''))
  );
  const createBtn = choices ? [...choices.querySelectorAll('button.primary')].find(
    b => /create new account/i.test(b.innerText || '')
  ) : null;
  const walletChoiceBtns = choices ? [...choices.querySelectorAll('button.primary')]
    .filter(b => !/create new account/i.test(b.innerText || ''))
    .map(b => (b.innerText || '').trim()) : [];
  const statusText = (document.querySelector('.ink-choices [role="status"]')?.innerText || '').trim();
  const alertText = (document.querySelector('.ink-choices [role="alert"]')?.innerText || '').trim();
  const humanCheck = document.querySelector('.human-check');
  const tsInput = document.querySelector('.human-check input[name="cf-turnstile-response"]');
  const tsTokenReady = Boolean(tsInput && typeof tsInput.value === 'string' && tsInput.value.trim().length > 10);
  const tsIframe = Boolean(document.querySelector('.human-check iframe'));
  const tsLoadError = Boolean(document.querySelector('.human-check + small[role="status"]'));
  return JSON.stringify({
    url: location.href,
    title: document.title,
    hasToken,
    hasChoices: Boolean(choices),
    heading,
    hasSignInWithWallet,
    walletChoiceBtns,
    hasCreateBtn: Boolean(createBtn && !createBtn.disabled),
    hasHumanCheck: Boolean(humanCheck),
    tsTokenReady,
    tsIframe,
    tsLoadError,
    statusText,
    alertText,
    bodyLen: (document.body?.innerText || '').trim().length,
  });
})()"""


@dataclass
class RegistrationSetupResult:
    status: str  # "turnstile_ready" | "already_authenticated" | "error"
    wallet_address: str
    cdp_port: int
    display: str
    chrome_pid: Optional[int]
    screenshot_path: Optional[str]
    ui_state: dict[str, Any]
    detail: str = ""


class WalletRegisterBrowserFlow:
    """Drives headed Chrome to DawnGlass Turnstile registration screen & watches for completion."""

    def __init__(
        self,
        config: BotConfig,
        logger: EventLogger,
        state_store: Optional[StateStore] = None,
        *,
        bridge: Optional[SIWEProviderBridge] = None,
        verify_token_fn: Optional[Callable[[str], dict[str, Any]]] = None,
    ):
        _assert_safe_browser_target(config.cdp_port, config.chrome_profile_dir)
        self.config = config
        self.logger = logger
        self.state = state_store or StateStore(config.state_dir / "bot_state.json")
        self.status_path = config.state_dir / "wallet_register_status.json"
        self.screenshot_path = config.logs_dir / "register_screen.png"
        self.completed_screenshot_path = config.logs_dir / "register_completed.png"
        self.chrome = HeadedChromeManager(config, logger)
        self.bridge = bridge or SIWEProviderBridge(
            key_path=config.wallet_key_path,
            expected_address=config.expected_wallet_address,
            expected_uri=config.base_url,
            logger=logger,
        )
        self._verify_token_fn = verify_token_fn

    def _write_status(self, payload: dict[str, Any]) -> None:
        self.status_path.parent.mkdir(parents=True, exist_ok=True)
        out = {
            **payload,
            "wallet_address": self.bridge.wallet_address,
            "cdp_port": self.config.cdp_port,
            "display": self.config.headed_display,
            "watcher_pid": os.getpid(),
            "chrome_pid": self.chrome.chrome_pid,
            "updated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        }
        tmp = self.status_path.with_suffix(".tmp")
        tmp.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        tmp.replace(self.status_path)

    def _verify_access_token(self, access_token: str) -> dict[str, Any]:
        if self._verify_token_fn is not None:
            return self._verify_token_fn(access_token)
        auth = WalletSIWEAuthenticator(
            key_path=self.config.wallet_key_path,
            base_url=self.config.base_url,
            expected_address=self.bridge.wallet_address,
        )
        return auth.check_session_methods(access_token)

    def persist_completed_session(self, access_token: str, methods: dict[str, Any]) -> dict[str, Any]:
        """Persist verified session token (0600), update account metadata & state, log completion."""
        save_session_token(
            session_path=self.config.session_path,
            access_token=access_token,
            wallet_address=self.bridge.wallet_address,
            chain_id=self.bridge.expected_chain_id,
            auth_method="wallet_siwe",
        )
        update_account_metadata(
            self.config.secrets_path,
            registration_status="wallet_registered",
            wallet_address=self.bridge.wallet_address,
            auth_method="wallet_siwe",
            session_file=str(self.config.session_path),
        )
        self.state.update(
            wallet_address=self.bridge.wallet_address,
            auth_mode="wallet",
            session_file=str(self.config.session_path),
            registration_status="wallet_registered",
            last_error=None,
        )
        summary = {
            "status": "wallet_registered",
            "wallet_address": self.bridge.wallet_address,
            "linked_address": methods.get("address"),
            "has_username": bool(methods.get("username")),
            "session_file": str(self.config.session_path),
        }
        self.logger.emit("wallet_register_completed", **summary)
        self._write_status(summary)
        return summary

    async def _attach_provider_and_focus(self, cdp: AsyncCDPSession, target_id: str) -> None:
        await cdp.call("Page.enable")
        await cdp.call("Runtime.enable")
        await cdp.call("Runtime.addBinding", {"name": BRIDGE_BINDING_NAME})
        provider_js = build_eip1193_provider_script(
            self.bridge.wallet_address,
            self.bridge.expected_chain_id,
        )
        await cdp.call("Page.addScriptToEvaluateOnNewDocument", {"source": provider_js})
        try:
            await cdp.eval_value(provider_js)
        except Exception:
            pass
        try:
            await cdp.call("Page.bringToFront")
            win = await cdp.call("Browser.getWindowForTarget", {"targetId": target_id})
            win_id = win.get("windowId")
            if win_id is not None:
                await cdp.call(
                    "Browser.setWindowBounds",
                    {"windowId": win_id, "bounds": {"windowState": "maximized"}},
                )
        except Exception:
            pass

    async def _get_ui_state(self, cdp: AsyncCDPSession) -> dict[str, Any]:
        raw = await cdp.eval_value(UI_STATE_JS)
        return json.loads(raw or "{}")

    async def _capture_png(self, cdp: AsyncCDPSession, out_path: Path) -> Optional[str]:
        try:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            res = await cdp.call("Page.captureScreenshot", {"format": "png"})
            if res.get("data"):
                out_path.write_bytes(base64.b64decode(res["data"]))
                return str(out_path)
        except Exception as exc:
            self.logger.emit("screenshot_failed", level="WARN", error=str(exc))
        return None

    async def _navigate_to_turnstile_in_session(
        self,
        cdp: AsyncCDPSession,
        target_id: str,
    ) -> RegistrationSetupResult:
        await self._attach_provider_and_focus(cdp, target_id)
        await cdp.call("Page.navigate", {"url": f"{self.config.base_url}/"})

        # Wait up to 20s for SPA boot
        ui: dict[str, Any] = {}
        for _ in range(40):
            await asyncio.sleep(0.5)
            try:
                ui = await self._get_ui_state(cdp)
                if ui.get("bodyLen", 0) > 20:
                    break
            except Exception:
                continue

        # Re-ensure EIP-1193 provider announced after SPA mount
        provider_js = build_eip1193_provider_script(
            self.bridge.wallet_address,
            self.bridge.expected_chain_id,
        )
        await cdp.eval_value(provider_js)

        ui = await self._get_ui_state(cdp)
        if ui.get("hasToken"):
            return RegistrationSetupResult(
                status="already_authenticated",
                wallet_address=self.bridge.wallet_address,
                cdp_port=self.config.cdp_port,
                display=self.config.headed_display,
                chrome_pid=self.chrome.chrome_pid,
                screenshot_path=None,
                ui_state=ui,
                detail="Session token already present in browser sessionStorage",
            )

        # Step 1: If neither wallet choices nor "Sign in with wallet" button is visible, click Sign in
        if not ui.get("hasChoices") and not ui.get("hasSignInWithWallet"):
            clicked = await cdp.eval_value(
                """(() => {
                  const btns = [...document.querySelectorAll('button')];
                  const signIn = btns.find(b => /^\\s*sign in\\s*$/i.test(b.innerText || ''))
                    || btns.find(b => /sign in/i.test(b.innerText || '') && !/wallet/i.test(b.innerText || ''));
                  if (signIn) { signIn.click(); return 'clicked:' + signIn.innerText.trim(); }
                  return 'none';
                })()"""
            )
            self.logger.emit("wallet_register_step_signin", result=clicked)
            for _ in range(16):
                await asyncio.sleep(0.5)
                ui = await self._get_ui_state(cdp)
                if ui.get("hasSignInWithWallet") or ui.get("hasChoices") or ui.get("hasToken"):
                    break

        # Step 2: Click "Sign in with wallet"
        if not ui.get("hasChoices") and not ui.get("hasToken"):
            clicked_wallet_btn = await cdp.eval_value(
                """(() => {
                  const btn = document.querySelector('button.ink-login')
                    || [...document.querySelectorAll('button')].find(b => /sign in with wallet/i.test(b.innerText || ''));
                  if (btn && !btn.disabled) { btn.click(); return 'clicked_ink_login'; }
                  return 'missing_ink_login';
                })()"""
            )
            self.logger.emit("wallet_register_step_wallet_btn", result=clicked_wallet_btn)
            for _ in range(20):
                await asyncio.sleep(0.5)
                ui = await self._get_ui_state(cdp)
                if ui.get("hasChoices") or ui.get("hasToken"):
                    break

        # Step 3: Wait for injected wallet choice button and click it to trigger SIWE #1
        if ui.get("hasChoices") and not ui.get("hasCreateBtn") and not ui.get("hasToken"):
            for attempt in range(20):
                ui = await self._get_ui_state(cdp)
                if ui.get("walletChoiceBtns"):
                    break
                if attempt in (2, 6):
                    await cdp.eval_value("window.__dgAnnounceProvider && window.__dgAnnounceProvider(); 'announced'")
                await asyncio.sleep(0.5)

            clicked_choice = await cdp.eval_value(
                """(() => {
                  const choices = document.querySelector('.ink-choices');
                  if (!choices) return 'no_choices';
                  const btns = [...choices.querySelectorAll('button.primary')]
                    .filter(b => !/create new account/i.test(b.innerText || ''));
                  if (!btns.length) return 'no_wallet_button';
                  const preferred = btns.find(b => /metamask|browser wallet/i.test(b.innerText || '')) || btns[0];
                  preferred.click();
                  return 'clicked:' + (preferred.innerText || '').trim();
                })()"""
            )
            self.logger.emit("wallet_register_step_select_wallet", result=clicked_choice)

            # Wait up to 25s for SIWE #1 signing + server unlinked/token response
            for _ in range(50):
                await asyncio.sleep(0.5)
                ui = await self._get_ui_state(cdp)
                if ui.get("hasToken"):
                    break
                if ui.get("hasCreateBtn") and ui.get("hasHumanCheck"):
                    break
                if ui.get("alertText") and not ui.get("statusText"):
                    break

        if ui.get("hasToken"):
            return RegistrationSetupResult(
                status="already_authenticated",
                wallet_address=self.bridge.wallet_address,
                cdp_port=self.config.cdp_port,
                display=self.config.headed_display,
                chrome_pid=self.chrome.chrome_pid,
                screenshot_path=None,
                ui_state=ui,
                detail="Wallet already linked; authenticated directly without Turnstile",
            )

        if ui.get("hasCreateBtn") and ui.get("hasHumanCheck"):
            # Wait briefly for Turnstile iframe to mount and scroll it cleanly into view
            for _ in range(16):
                await asyncio.sleep(0.5)
                ui = await self._get_ui_state(cdp)
                if ui.get("tsIframe") or ui.get("tsTokenReady") or ui.get("tsLoadError"):
                    await asyncio.sleep(1.5)
                    ui = await self._get_ui_state(cdp)
                    break

            await cdp.eval_value(
                """(() => {
                  const el = document.querySelector('.ink-choices');
                  if (el) el.scrollIntoView({ behavior: 'instant', block: 'center' });
                  return 'scrolled';
                })()"""
            )
            try:
                await cdp.call("Page.bringToFront")
            except Exception:
                pass
            shot = await self._capture_png(cdp, self.screenshot_path)
            status = "turnstile_ready"
            detail = (
                "Turnstile screen ready in headed Chrome on DISPLAY :78; "
                "owner can complete Turnstile via noVNC."
            )
            if ui.get("tsLoadError"):
                detail = "Turnstile widget reported load error; owner should inspect via noVNC."
            self.logger.emit(
                "wallet_register_turnstile_ready",
                screenshot=shot,
                heading=ui.get("heading"),
                ts_iframe=ui.get("tsIframe"),
                ts_load_error=ui.get("tsLoadError"),
                alert=ui.get("alertText"),
            )
            self._write_status({
                "status": "awaiting_owner_turnstile",
                "screenshot_path": shot,
                "ui_state": ui,
                "detail": detail,
            })
            return RegistrationSetupResult(
                status=status,
                wallet_address=self.bridge.wallet_address,
                cdp_port=self.config.cdp_port,
                display=self.config.headed_display,
                chrome_pid=self.chrome.chrome_pid,
                screenshot_path=shot,
                ui_state=ui,
                detail=detail,
            )

        # Fallback: did not reach expected Turnstile screen
        shot = await self._capture_png(cdp, self.screenshot_path)
        detail = f"Did not reach Turnstile registration screen (alert={ui.get('alertText')!r})"
        self.logger.emit("wallet_register_setup_incomplete", level="WARN", screenshot=shot, ui_state=ui)
        self._write_status({
            "status": "setup_incomplete",
            "screenshot_path": shot,
            "ui_state": ui,
            "detail": detail,
        })
        return RegistrationSetupResult(
            status="error",
            wallet_address=self.bridge.wallet_address,
            cdp_port=self.config.cdp_port,
            display=self.config.headed_display,
            chrome_pid=self.chrome.chrome_pid,
            screenshot_path=shot,
            ui_state=ui,
            detail=detail,
        )

    async def _poll_step(
        self,
        cdp: AsyncCDPSession,
        *,
        last_click_ts: float,
        auto_clicks: int,
        last_alert: str,
        max_auto_clicks: int = 3,
    ) -> tuple[Optional[dict[str, Any]], float, int, str]:
        """Execute a single watcher poll iteration. Returns (completed_summary_or_None, ...)."""
        ui = await self._get_ui_state(cdp)

        if ui.get("hasToken"):
            token = await cdp.eval_value("sessionStorage.getItem('vestigia.accessToken') || ''")
            if isinstance(token, str) and token.strip():
                methods = self._verify_access_token(token.strip())
                summary = self.persist_completed_session(token.strip(), methods)
                return summary, last_click_ts, auto_clicks, last_alert

        alert = str(ui.get("alertText") or "")
        if alert and alert != last_alert:
            last_alert = alert
            self.logger.emit("wallet_register_ui_alert", level="WARN", alert=alert)
            self._write_status({
                "status": "awaiting_owner_turnstile",
                "screenshot_path": str(self.screenshot_path) if self.screenshot_path.exists() else None,
                "ui_state": ui,
                "last_alert": alert,
            })

        now = time.time()
        if (
            ui.get("hasCreateBtn")
            and ui.get("tsTokenReady")
            and not ui.get("statusText")
            and auto_clicks < max_auto_clicks
            and (now - last_click_ts) >= 6.0
        ):
            # Brief delay to let Turnstile React onToken callback commit state before clicking
            await asyncio.sleep(0.4)
            click_res = await cdp.eval_value(
                """(() => {
                  const btn = [...document.querySelectorAll('.ink-choices button.primary')]
                    .find(b => /create new account/i.test(b.innerText || ''));
                  if (btn && !btn.disabled) { btn.click(); return 'clicked_create_new_account'; }
                  return 'create_btn_unavailable';
                })()"""
            )
            last_click_ts = time.time()
            auto_clicks += 1
            self.logger.emit(
                "wallet_register_auto_clicked_create",
                attempt=auto_clicks,
                result=click_res,
            )

        return None, last_click_ts, auto_clicks, last_alert

    async def _watch_loop_in_session(
        self,
        cdp: AsyncCDPSession,
        *,
        poll_interval_s: float = 2.0,
        timeout_s: float = 21600.0,
        close_chrome_on_complete: bool = True,
    ) -> dict[str, Any]:
        deadline = time.time() + timeout_s
        last_click_ts = 0.0
        auto_clicks = 0
        last_alert = ""

        while time.time() < deadline:
            completed, last_click_ts, auto_clicks, last_alert = await self._poll_step(
                cdp,
                last_click_ts=last_click_ts,
                auto_clicks=auto_clicks,
                last_alert=last_alert,
            )
            if completed is not None:
                await self._capture_png(cdp, self.completed_screenshot_path)
                if close_chrome_on_complete:
                    self.chrome.stop()
                return completed
            await asyncio.sleep(poll_interval_s)

        self.logger.emit("wallet_register_watch_timeout", level="WARN", timeout_s=timeout_s)
        self._write_status({"status": "watch_timeout", "timeout_s": timeout_s})
        return {"status": "timeout", "timeout_s": timeout_s}

    def run_register_browser(
        self,
        *,
        restart_chrome: bool = True,
        watch: bool = False,
        poll_interval_s: float = 2.0,
        timeout_s: float = 21600.0,
        close_chrome_on_complete: bool = True,
    ) -> dict[str, Any]:
        """Launch headed Chrome on DISPLAY :78, reach Turnstile screen, and optionally watch until done."""
        import websockets  # Lazy import so offline tests work without live sockets

        lock = ProcessLock(self.config.state_dir / "wallet_register_watch.lock") if watch else None
        if lock is not None and not lock.acquire():
            self.logger.emit("wallet_register_watch_lock_busy", level="INFO")
            return {"status": "skipped", "reason": "watcher_lock_held"}

        try:
            async def _run() -> dict[str, Any]:
                target = self.chrome.ensure_started(restart=restart_chrome)
                ws_url = target["webSocketDebuggerUrl"]
                target_id = target["id"]
                async with websockets.connect(ws_url, max_size=20 * 1024 * 1024) as ws:
                    cdp = AsyncCDPSession(ws, self.bridge, self.logger)
                    await cdp.start()
                    try:
                        setup = await self._navigate_to_turnstile_in_session(cdp, target_id)
                        if setup.status == "already_authenticated":
                            token = await cdp.eval_value("sessionStorage.getItem('vestigia.accessToken') || ''")
                            methods = self._verify_access_token(str(token).strip())
                            completed = self.persist_completed_session(str(token).strip(), methods)
                            if close_chrome_on_complete:
                                self.chrome.stop()
                            return completed
                        if not watch or setup.status != "turnstile_ready":
                            return {
                                "status": setup.status,
                                "wallet_address": setup.wallet_address,
                                "cdp_port": setup.cdp_port,
                                "display": setup.display,
                                "chrome_pid": setup.chrome_pid,
                                "screenshot_path": setup.screenshot_path,
                                "ui_state": setup.ui_state,
                                "detail": setup.detail,
                            }
                        try:
                            return await self._watch_loop_in_session(
                                cdp,
                                poll_interval_s=poll_interval_s,
                                timeout_s=timeout_s,
                                close_chrome_on_complete=close_chrome_on_complete,
                            )
                        except Exception as exc:
                            self.logger.emit("wallet_register_watch_reconnect", level="WARN", error=str(exc))
                    finally:
                        await cdp.close()
                # If the initial WS disconnected mid-watch, fall back to reconnecting loop
                return await self._reconnect_watch_loop(
                    poll_interval_s=poll_interval_s,
                    timeout_s=timeout_s,
                    close_chrome_on_complete=close_chrome_on_complete,
                )

            return asyncio.run(_run())
        finally:
            if lock is not None:
                lock.release()

    async def _reconnect_watch_loop(
        self,
        *,
        poll_interval_s: float = 2.0,
        timeout_s: float = 21600.0,
        close_chrome_on_complete: bool = True,
    ) -> dict[str, Any]:
        import websockets

        deadline = time.time() + timeout_s
        while time.time() < deadline:
            if not self.chrome.is_cdp_open():
                self.logger.emit("wallet_register_chrome_gone", level="WARN", port=self.config.cdp_port)
                self._write_status({"status": "chrome_closed"})
                return {"status": "chrome_closed"}
            try:
                target = self.chrome.pick_target()
                pids = find_bot_chrome_pids(self.config.cdp_port, self.config.chrome_profile_dir)
                self.chrome.chrome_pid = pids[0] if pids else self.chrome.chrome_pid
                async with websockets.connect(
                    target["webSocketDebuggerUrl"], max_size=20 * 1024 * 1024
                ) as ws:
                    cdp = AsyncCDPSession(ws, self.bridge, self.logger)
                    await cdp.start()
                    try:
                        await self._attach_provider_and_focus(cdp, target["id"])
                        remaining = max(1.0, deadline - time.time())
                        return await self._watch_loop_in_session(
                            cdp,
                            poll_interval_s=poll_interval_s,
                            timeout_s=remaining,
                            close_chrome_on_complete=close_chrome_on_complete,
                        )
                    finally:
                        await cdp.close()
            except Exception as exc:
                self.logger.emit("wallet_register_watch_reconnect", level="WARN", error=str(exc))
                await asyncio.sleep(2.0)
        self._write_status({"status": "watch_timeout", "timeout_s": timeout_s})
        return {"status": "timeout", "timeout_s": timeout_s}

    def run_watcher_only(
        self,
        *,
        poll_interval_s: float = 2.0,
        timeout_s: float = 21600.0,
        close_chrome_on_complete: bool = True,
    ) -> dict[str, Any]:
        """Attach to already-running headed Chrome on CDP 9225 and watch until Turnstile + SIWE #2 finishes."""
        lock = ProcessLock(self.config.state_dir / "wallet_register_watch.lock")
        if not lock.acquire():
            self.logger.emit("wallet_register_watch_lock_busy", level="INFO")
            return {"status": "skipped", "reason": "watcher_lock_held"}

        try:
            self.logger.emit(
                "wallet_register_watch_started",
                port=self.config.cdp_port,
                poll_interval_s=poll_interval_s,
                timeout_s=timeout_s,
            )
            return asyncio.run(
                self._reconnect_watch_loop(
                    poll_interval_s=poll_interval_s,
                    timeout_s=timeout_s,
                    close_chrome_on_complete=close_chrome_on_complete,
                )
            )
        finally:
            lock.release()
