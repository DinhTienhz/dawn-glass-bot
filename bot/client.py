"""DawnGlass Phase-1 Browser (dedicated Chrome CDP) & Gameplay API Client.

Safety guarantees:
- Dedicated Chrome profile & CDP port (default 9225), NEVER touches port 9223 (x-browser.service).
- NEVER calls /v1/auth/register or attempts to solve/bypass Cloudflare Turnstile.
- NEVER calls /v1/payments/* (Gold Exchange) or sends any on-chain transaction/approval in Phase 1.
- Wallet auth uses strict off-chain SIWE (EIP-4361) via WalletSIWEAuthenticator (domain/URI/chainId verified).
- NEVER logs or prints private keys, signatures, passwords, access tokens, or cookies.
"""
from __future__ import annotations

import asyncio
import base64
import datetime
import http.client
import json
import os
import posixpath
import random
import socket
import stat
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from .colyseus import ColyseusCommandError, ColyseusMatchmakeHttpError, WorldChannelClient
from .config import BotConfig
from .humanize import HumanScheduler
from .logger import EventLogger
from .wallet_auth import (
    DEFAULT_PROGRESS_HEADER,
    WalletAuthResult,
    WalletSIWEAuthenticator,
    WalletTurnstileRegistrationBlocker,
    load_session_token,
    save_session_token,
    write_json_0600,
)


# Strict Phase-1 blocked URL prefixes for general gameplay API client
# (Wallet SIWE login runs exclusively through WalletSIWEAuthenticator with strict SIWE validation)
BLOCKED_API_PREFIXES = (
    "/v1/payments/",
    "/v1/auth/register",
    "/v1/auth/challenges",
    "/v1/auth/verifications",
    "/v1/auth/unlink",
)


class TurnstileRegistrationBlocker(RuntimeError):
    """Raised when the account still requires owner Turnstile registration."""


class ApiHttpError(RuntimeError):
    """HTTP error returned by the DawnGlass REST API with status & parsed error code."""

    def __init__(self, status: int, method: str, path: str, body: str, code: Optional[str] = None):
        super().__init__(f"HTTP {status} on {method} {path}: {body}")
        self.status = status
        self.method = method
        self.path = path
        self.body = body
        self.code = code


@dataclass
class AccountCredentials:
    email: str
    password: str
    registration_status: str
    turnstile_site_key: str
    wallet_address: str = ""


def load_credentials(secrets_path: Path) -> AccountCredentials:
    if not secrets_path.exists():
        raise FileNotFoundError(f"Credentials file missing: {secrets_path}")
    st = os.stat(secrets_path)
    mode = stat.S_IMODE(st.st_mode)
    if mode & 0o077:
        raise PermissionError(
            f"Refusing to read {secrets_path} with insecure permissions {oct(mode)}; expected 0o600"
        )
    raw = json.loads(secrets_path.read_text(encoding="utf-8"))
    return AccountCredentials(
        email=str(raw["email"]),
        password=str(raw["password"]),
        registration_status=str(raw.get("registration_status", "unknown")),
        turnstile_site_key=str(raw.get("turnstile_site_key", "")),
        wallet_address=str(raw.get("wallet_address") or raw.get("wallet_reference_phase2_only") or ""),
    )


def update_account_metadata(
    secrets_path: Path,
    *,
    registration_status: Optional[str] = None,
    wallet_address: Optional[str] = None,
    auth_method: Optional[str] = None,
    session_file: Optional[str] = None,
) -> None:
    """Update non-secret status fields in dawnglass-account.json while preserving email/password & 0600 mode."""
    if not secrets_path.exists():
        return
    st = os.stat(secrets_path)
    mode = stat.S_IMODE(st.st_mode)
    if mode & 0o077:
        raise PermissionError(
            f"Refusing to update {secrets_path} with insecure permissions {oct(mode)}; expected 0o600"
        )
    raw = json.loads(secrets_path.read_text(encoding="utf-8"))
    if registration_status is not None:
        raw["registration_status"] = registration_status
    if wallet_address is not None:
        raw["wallet_address"] = wallet_address
    if auth_method is not None:
        raw["auth_method"] = auth_method
    if session_file is not None:
        raw["session_file"] = session_file
    raw["updated_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    write_json_0600(secrets_path, raw)


class DedicatedChromeCDP:
    """Manages an isolated headed Chrome process on DISPLAY :78, CDP port 9225 (never 9223)."""

    def __init__(self, config: BotConfig, logger: EventLogger):
        if config.cdp_port == 9223:
            raise ValueError("Refusing to use CDP port 9223 (reserved for x-browser.service)")
        self.config = config
        self.logger = logger
        self._proc: Optional[subprocess.Popen] = None
        self._ws_url: Optional[str] = None

    def _port_open(self) -> bool:
        s = socket.socket()
        try:
            s.settimeout(0.5)
            s.connect(("127.0.0.1", self.config.cdp_port))
            return True
        except OSError:
            return False
        finally:
            s.close()

    def start(self) -> str:
        self.config.chrome_profile_dir.mkdir(parents=True, exist_ok=True)
        if not self._port_open():
            env = dict(os.environ)
            env["DISPLAY"] = self.config.headed_display
            env.pop("WAYLAND_DISPLAY", None)
            cmd = [
                self.config.chrome_binary,
                "--ozone-platform=x11",
                f"--user-data-dir={self.config.chrome_profile_dir}",
                "--password-store=basic",
                f"--remote-debugging-port={self.config.cdp_port}",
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
            self._proc = subprocess.Popen(
                cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env
            )
            self.logger.emit(
                "chrome_started",
                port=self.config.cdp_port,
                pid=self._proc.pid,
                mode="headed",
                display=self.config.headed_display,
            )

        for _ in range(50):
            try:
                with urllib.request.urlopen(
                    f"http://127.0.0.1:{self.config.cdp_port}/json/list", timeout=1.5
                ) as resp:
                    tabs = json.loads(resp.read().decode("utf-8"))
                for t in tabs:
                    if t.get("type") == "page" and t.get("webSocketDebuggerUrl"):
                        self._ws_url = t["webSocketDebuggerUrl"]
                        return self._ws_url
            except Exception:
                time.sleep(0.2)
        if self._proc is not None:
            self.stop()
        raise RuntimeError(f"Timed out waiting for dedicated Chrome CDP on port {self.config.cdp_port}")

    def stop(self) -> None:
        if self._proc is not None:
            self._proc.terminate()
            try:
                self._proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self._proc.kill()
            self.logger.emit("chrome_stopped", port=self.config.cdp_port)
            self._proc = None
        self._ws_url = None

    async def _eval_session(self, fn):
        import websockets  # Lazy import so offline unit tests don't require websockets

        if not self._ws_url:
            self.start()
        async with websockets.connect(self._ws_url, max_size=20 * 1024 * 1024) as ws:
            msg_id = 0

            async def call(method: str, params: Optional[dict[str, Any]] = None) -> dict[str, Any]:
                nonlocal msg_id
                msg_id += 1
                await ws.send(json.dumps({"id": msg_id, "method": method, "params": params or {}}))
                while True:
                    raw = json.loads(await ws.recv())
                    if raw.get("id") == msg_id:
                        if "error" in raw:
                            raise RuntimeError(f"CDP {method} failed: {raw['error']}")
                        return raw.get("result", {})

            await call("Page.enable")
            await call("Runtime.enable")
            return await fn(call)

    def capture_screenshot(self, out_path: Path) -> Optional[Path]:
        # Only capture screenshots when dedicated Chrome is already active; never spawn a blank
        # headed browser window just to capture an API/network error in wallet mode.
        if self._proc is None and not self._ws_url:
            return None
        out_path.parent.mkdir(parents=True, exist_ok=True)

        async def _shot(call):
            res = await call("Page.captureScreenshot", {"format": "png"})
            if res.get("data"):
                out_path.write_bytes(base64.b64decode(res["data"]))
                return out_path
            return None

        try:
            return asyncio.run(self._eval_session(_shot))
        except Exception as exc:
            self.logger.emit("screenshot_failed", level="WARN", error=str(exc))
            return None

    def browser_login_and_get_token(
        self,
        email: str,
        password: str,
        scheduler: HumanScheduler,
    ) -> str:
        """Open DawnGlass in dedicated Chrome, sign in via UI (no Turnstile), return accessToken."""
        async def _flow(call):
            await call("Page.navigate", {"url": f"{self.config.base_url}/"})
            await asyncio.sleep(2.5 + scheduler.sample_action_delay() * 0.4)

            # Check if sessionStorage already holds an accessToken
            existing = await call(
                "Runtime.evaluate",
                {"expression": "sessionStorage.getItem('vestigia.accessToken') || ''", "returnByValue": True},
            )
            tok = (existing.get("result") or {}).get("value") or ""
            if tok:
                return tok

            # Click "Sign in" button in landing header if login form is not open yet
            await call(
                "Runtime.evaluate",
                {
                    "expression": """(() => {
                        const inp = document.querySelector('#account-username');
                        if (inp) return 'form_open';
                        const btn = [...document.querySelectorAll('button')].find(b => /sign in/i.test(b.innerText));
                        if (btn) { btn.click(); return 'clicked_signin'; }
                        return 'no_button';
                    })()""",
                    "returnByValue": True,
                },
            )
            await asyncio.sleep(scheduler.sample_action_delay())

            # Fill email + password using React-compatible native setter (NEVER logged!)
            fill_js = f"""(() => {{
                const u = document.querySelector('#account-username');
                const p = document.querySelector('#account-password');
                if (!u || !p) return 'missing_inputs';
                const setVal = (el, val) => {{
                    const setter = Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, 'value').set;
                    setter.call(el, val);
                    el.dispatchEvent(new Event('input', {{ bubbles: true }}));
                    el.dispatchEvent(new Event('change', {{ bubbles: true }}));
                }};
                setVal(u, {json.dumps(email)});
                setVal(p, {json.dumps(password)});
                return 'filled';
            }})()"""
            fill_res = await call("Runtime.evaluate", {"expression": fill_js, "returnByValue": True})
            if (fill_res.get("result") or {}).get("value") != "filled":
                raise RuntimeError(f"Login form inputs unavailable: {fill_res}")

            await asyncio.sleep(scheduler.sample_action_delay())
            # Submit login form
            await call(
                "Runtime.evaluate",
                {
                    "expression": """(() => {
                        const form = document.querySelector('form.account-login');
                        if (!form) return 'no_form';
                        const btn = form.querySelector('button[type="submit"]');
                        if (btn) { btn.click(); return 'submitted'; }
                        return 'no_submit';
                    })()""",
                    "returnByValue": True,
                },
            )

            # Wait up to 10s for sessionStorage['vestigia.accessToken'] or alert error
            for _ in range(20):
                await asyncio.sleep(0.5)
                chk = await call(
                    "Runtime.evaluate",
                    {
                        "expression": """JSON.stringify({
                            token: sessionStorage.getItem('vestigia.accessToken') || '',
                            alert: (document.querySelector('form.account-login [role="alert"]')?.innerText || '').trim()
                        })""",
                        "returnByValue": True,
                    },
                )
                val = json.loads((chk.get("result") or {}).get("value") or "{}")
                if val.get("token"):
                    return str(val["token"])
                if val.get("alert"):
                    raise RuntimeError(f"Login rejected by server: {val['alert']}")
            raise RuntimeError("Timed out waiting for login accessToken in browser")

        return asyncio.run(self._eval_session(_flow))


class DawnGlassClient:
    """Official Phase-1 gameplay REST + browser login client with strict safety guards."""

    USER_AGENT = (
        "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/158.0.0.0 Safari/537.36"
    )

    def __init__(self, config: BotConfig, logger: EventLogger, scheduler: HumanScheduler):
        self.config = config
        self.logger = logger
        self.scheduler = scheduler
        self.chrome = DedicatedChromeCDP(config, logger)
        self._access_token: Optional[str] = None
        self.creds = load_credentials(config.secrets_path)
        self.wallet_auth = WalletSIWEAuthenticator(
            key_path=config.wallet_key_path,
            base_url=config.base_url,
            expected_address=config.expected_wallet_address,
        )
        self.last_wallet_auth: Optional[WalletAuthResult] = None
        self._world_channels: dict[str, WorldChannelClient] = {}
        self._last_movement_ready_at_ms: dict[str, int] = {}

    def _assert_path_allowed(self, path: str, method: str = "GET") -> None:
        raw_path = urllib.parse.urlsplit(str(path)).path or str(path)
        decoded = raw_path
        for _ in range(3):
            nxt = urllib.parse.unquote(decoded)
            if nxt == decoded:
                break
            decoded = nxt
        candidates: list[str] = []
        for p in (raw_path, decoded):
            norm = posixpath.normpath(p)
            if p.endswith("/") and not norm.endswith("/"):
                norm += "/"
            candidates.extend((p, norm))
        method_up = str(method or "GET").strip().upper()
        for cand in candidates:
            cand_low = cand.lower()
            for blocked in BLOCKED_API_PREFIXES:
                if cand_low.startswith(blocked):
                    raise PermissionError(
                        f"Phase-1 safety guard blocked API call to '{path}'"
                    )
            # Phase 1: never buy anything on the player market (hard block, no opt-in)
            if "/v1/market/" in cand_low or cand_low.startswith("/v1/market"):
                segs = [seg for seg in cand_low.split("/") if seg]
                if "purchase" in segs:
                    raise PermissionError(
                        f"Phase-1 safety guard blocked market purchase call to '{path}'"
                    )
            # Phase 1: never delete characters (hard block, no opt-in; covers case, encoding, trailing/no slash)
            if method_up == "DELETE":
                cand_stripped = cand_low.rstrip("/")
                if (
                    cand_stripped == "/v1/characters"
                    or cand_low.startswith("/v1/characters/")
                    or "/v1/characters/" in cand_low
                ):
                    raise PermissionError(
                        f"Phase-1 safety guard blocked character deletion '{path}'"
                    )

    def api_request(
        self,
        path: str,
        method: str = "GET",
        body: Optional[Any] = None,
        idempotent: bool = False,
        auth_required: bool = True,
        *,
        _auth_retried: bool = False,
        max_retries: int = 3,
    ) -> dict[str, Any]:
        method_up = str(method or "GET").strip().upper()
        self._assert_path_allowed(path, method=method_up)
        idem_key = str(uuid.uuid4()) if idempotent else None
        data_bytes = json.dumps(body).encode("utf-8") if body is not None else None
        safe_to_retry_transport = method_up in ("GET", "PUT", "HEAD") or idempotent

        for attempt in range(max(1, max_retries)):
            headers = {
                "User-Agent": self.USER_AGENT,
                "Accept": "application/json",
                "Accept-Language": "en-US,en;q=0.9",
                "Origin": self.config.base_url,
                "Referer": f"{self.config.base_url}/",
                "X-Dawnglass-Progress": DEFAULT_PROGRESS_HEADER,
            }
            if auth_required:
                if not self._access_token:
                    raise RuntimeError("Not authenticated; call login() first")
                headers["Authorization"] = f"Bearer {self._access_token}"
            if idem_key:
                headers["Idempotency-Key"] = idem_key
            if body is not None:
                headers["Content-Type"] = "application/json"

            req = urllib.request.Request(
                url=f"{self.config.base_url}{path}",
                data=data_bytes,
                headers=headers,
                method=method_up,
            )
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    raw = resp.read().decode("utf-8")
                    parsed = json.loads(raw) if raw else {}
                    return parsed.get("data", parsed) if isinstance(parsed, dict) else parsed
            except urllib.error.HTTPError as e:
                err_body = e.read().decode("utf-8", errors="ignore")[:400]
                ra_hdr = e.headers.get("Retry-After") if e.headers else None
                status_code = e.code
                try:
                    e.close()
                except Exception:
                    pass
                err_code = None
                try:
                    parsed_err = json.loads(err_body)
                    if isinstance(parsed_err, dict):
                        err_obj = parsed_err.get("error")
                        if isinstance(err_obj, dict):
                            err_code = err_obj.get("code")
                except Exception:
                    pass

                # Single automatic token refresh on 401 Unauthorized
                if status_code == 401 and auth_required and not _auth_retried:
                    self.logger.emit("api_401_refresh", level="WARN", method=method_up, path=path)
                    self.refresh_auth()
                    return self.api_request(
                        path,
                        method=method_up,
                        body=body,
                        idempotent=idempotent,
                        auth_required=auth_required,
                        _auth_retried=True,
                        max_retries=max_retries,
                    )

                # Bounded backoff retry on 429 or transient 5xx (only when retry-safe)
                retryable_status = (
                    status_code == 429
                    or status_code == 503
                    or (status_code in (500, 502, 504) and safe_to_retry_transport)
                )
                if retryable_status and attempt + 1 < max_retries:
                    retry_after = 0.0
                    try:
                        if ra_hdr:
                            retry_after = min(15.0, max(0.5, float(ra_hdr)))
                    except Exception:
                        retry_after = 0.0
                    wait_s = retry_after if retry_after > 0 else min(8.0, (0.8 * (2**attempt)) + random.uniform(0.1, 0.5))
                    self.logger.emit(
                        "api_retry_backoff",
                        level="WARN",
                        status=status_code,
                        method=method_up,
                        path=path,
                        attempt=attempt + 1,
                        wait_s=round(wait_s, 2),
                    )
                    time.sleep(wait_s)
                    continue
                raise ApiHttpError(status_code, method_up, path, err_body, code=err_code) from e
            except (urllib.error.URLError, TimeoutError, ConnectionError, http.client.HTTPException) as exc:
                if safe_to_retry_transport and attempt + 1 < max_retries:
                    wait_s = min(8.0, (0.8 * (2**attempt)) + random.uniform(0.1, 0.5))
                    self.logger.emit(
                        "api_transport_retry",
                        level="WARN",
                        method=method_up,
                        path=path,
                        attempt=attempt + 1,
                        wait_s=round(wait_s, 2),
                        error=str(exc),
                    )
                    time.sleep(wait_s)
                    continue
                raise
        raise RuntimeError(f"API request exhausted retries: {method_up} {path}")

    def public_health_snapshot(self) -> dict[str, Any]:
        """Read-only public GET calls (no auth required)."""
        online = self.api_request("/v1/world/online", auth_required=False)
        features = self.api_request("/v1/features", auth_required=False)
        signup = self.api_request("/v1/auth/sign-up", auth_required=False)
        ink = self.api_request("/v1/auth/ink", auth_required=False)
        return {
            "online": online,
            "features": features,
            "ink": ink,
            "turnstile_active": bool(signup.get("siteKey")),
        }

    def get_auth_methods(self) -> dict[str, Any]:
        """Read-only authenticated endpoint (`GET /v1/auth/methods`) to verify active session."""
        return self.api_request("/v1/auth/methods")

    def ensure_registered(self) -> None:
        if self.creds.registration_status not in ("registered", "wallet_registered"):
            raise TurnstileRegistrationBlocker(
                f"Account {self.creds.email} has status '{self.creds.registration_status}'. "
                f"Cloudflare Turnstile (siteKey={self.creds.turnstile_site_key}) gates account creation "
                "(/v1/auth/register and wallet purpose='register'). "
                "Owner must register once in a normal browser and complete Turnstile."
            )

    def _try_resume_saved_session(self) -> bool:
        """Check if 0600 session file has a live accessToken via read-only GET /v1/auth/methods.

        Only falls back to fresh SIWE login on explicit 401/403 (expired/invalid token);
        transient 5xx/network errors are propagated so a temporary server outage never
        triggers unnecessary SIWE re-signing or corrupts a valid session.
        """
        saved = load_session_token(self.config.session_path)
        if not saved or not saved.get("accessToken"):
            return False
        self._access_token = str(saved["accessToken"])
        try:
            methods = self.api_request("/v1/auth/methods", _auth_retried=True)
            self.logger.emit(
                "session_resumed",
                auth_method=saved.get("auth_method", "saved_session"),
                wallet_address=methods.get("address") or saved.get("wallet_address"),
                has_username=bool(methods.get("username")),
            )
            return True
        except ApiHttpError as exc:
            if exc.status in (401, 403):
                self._access_token = None
                self.logger.emit("saved_session_expired", level="WARN", status=exc.status)
                return False
            self._access_token = None
            raise

    def refresh_auth(self) -> None:
        """Force re-authentication after a 401 and reset world WebSocket channels."""
        old_token = self._access_token
        self._access_token = None
        for ch in list(self._world_channels.values()):
            try:
                ch.close()
            except Exception:
                pass
        self._world_channels.clear()
        # Only skip saved session if it still contains the exact token that just failed 401
        saved = load_session_token(self.config.session_path)
        skip_saved = bool(saved and old_token and str(saved.get("accessToken")) == old_token)
        if self.config.auth_mode == "wallet":
            self.login_with_wallet(skip_saved_session=skip_saved)
        else:
            self.login(prefer_browser=True, force=True, skip_saved_session=skip_saved)

    def login_with_wallet(self, *, skip_saved_session: bool = False) -> WalletAuthResult:
        """Authenticate via strict off-chain HTTP SIWE flow (Ink 57073, no on-chain tx)."""
        if not skip_saved_session and self._try_resume_saved_session():
            addr = self.creds.wallet_address or self.config.expected_wallet_address
            return WalletAuthResult(status="authenticated", wallet_address=addr, chain_id=57073, unlinked=False)

        res = self.wallet_auth.authenticate(purpose="login")
        self.last_wallet_auth = res

        if res.status == "authenticated" and res.access_token:
            self._access_token = res.access_token
            save_session_token(
                session_path=self.config.session_path,
                access_token=res.access_token,
                wallet_address=res.wallet_address,
                chain_id=res.chain_id,
                auth_method="wallet_siwe",
            )
            methods = self.get_auth_methods()
            update_account_metadata(
                self.config.secrets_path,
                registration_status="wallet_registered",
                wallet_address=res.wallet_address,
                auth_method="wallet_siwe",
                session_file=str(self.config.session_path),
            )
            self.creds = load_credentials(self.config.secrets_path)
            self.logger.emit(
                "wallet_login_success",
                method="http_siwe",
                wallet_address=res.wallet_address,
                chain_id=res.chain_id,
                linked_address=methods.get("address"),
                has_username=bool(methods.get("username")),
                session_file=str(self.config.session_path),
            )
            return res

        # Unlinked wallet -> creating a new account requires Cloudflare Turnstile (purpose="register")
        update_account_metadata(
            self.config.secrets_path,
            registration_status="wallet_unlinked_turnstile_required",
            wallet_address=res.wallet_address,
            auth_method="wallet_siwe",
        )
        self.creds = load_credentials(self.config.secrets_path)
        self.logger.emit(
            "wallet_unlinked_turnstile_blocker",
            level="WARN",
            wallet_address=res.wallet_address,
            chain_id=res.chain_id,
        )
        raise WalletTurnstileRegistrationBlocker(
            f"Wallet {res.wallet_address} verified SIWE login challenge cleanly, but server returned "
            "unlinked=true (no DawnGlass account exists yet for this wallet). Creating a new wallet account "
            "via POST /v1/auth/challenges (purpose='register') requires Cloudflare Turnstile (403 HUMAN_CHECK, "
            f"siteKey={self.creds.turnstile_site_key}). Owner must complete wallet registration once in a visible "
            "browser ('Sign in with wallet' -> Turnstile -> 'Create new account'); subsequent SIWE logins require no Turnstile."
        )

    def login(self, prefer_browser: bool = True, *, force: bool = False, skip_saved_session: bool = False) -> None:
        if self._access_token and not force:
            return
        if self.config.auth_mode == "wallet":
            self.login_with_wallet(skip_saved_session=skip_saved_session)
            return

        if not skip_saved_session and self._try_resume_saved_session():
            return

        self.ensure_registered()
        if prefer_browser:
            self.chrome.start()
            self._access_token = self.chrome.browser_login_and_get_token(
                email=self.creds.email,
                password=self.creds.password,
                scheduler=self.scheduler,
            )
            save_session_token(
                session_path=self.config.session_path,
                access_token=self._access_token,
                wallet_address=self.creds.wallet_address or self.config.expected_wallet_address,
                auth_method="email_browser",
            )
            self.logger.emit("login_success", method="browser_cdp", email=self.creds.email)
            return
        # Direct login fallback (POST /v1/auth/login requires no Turnstile)
        res = self.api_request(
            "/v1/auth/login",
            method="POST",
            body={"email": self.creds.email, "password": self.creds.password},
            auth_required=False,
        )
        tok = res.get("accessToken")
        if not tok:
            raise RuntimeError("Login response missing accessToken")
        self._access_token = str(tok)
        save_session_token(
            session_path=self.config.session_path,
            access_token=self._access_token,
            wallet_address=self.creds.wallet_address or self.config.expected_wallet_address,
            auth_method="email_http",
        )
        self.logger.emit("login_success", method="http_login", email=self.creds.email)

    def close(self) -> None:
        for ch in list(self._world_channels.values()):
            try:
                ch.close()
            except Exception:
                pass
        self._world_channels.clear()
        self.chrome.stop()

    def capture_error_screenshot(self, tag: str = "error") -> Optional[Path]:
        ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        out = self.config.logs_dir / f"{tag}_{ts}.png"
        return self.chrome.capture_screenshot(out)

    # --- Gameplay endpoints (strictly matching `api-2OfxS1yM.js`) ---

    def list_characters(self) -> list[dict[str, Any]]:
        res = self.api_request("/v1/characters")
        return res if isinstance(res, list) else res.get("characters", [])

    def create_character(self, name: str, class_id: str = "farstrider") -> dict[str, Any]:
        appearance = {
            "skinColor": "#d7ba91",
            "hairColor": "#594a36",
            "outfitColor": "#658252",
            "accentColor": "#8eaa6a",
        }
        return self.api_request(
            "/v1/characters",
            method="POST",
            body={"name": name, "classId": class_id, "appearance": appearance},
            idempotent=True,
        )

    def get_character(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/characters/{char_id}")

    def get_world(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/world/{char_id}")

    def reset_attributes(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/characters/{char_id}/attributes/reset", method="POST", body={})

    def set_attributes(self, char_id: str, attributes: dict[str, int]) -> dict[str, Any]:
        return self.api_request(
            f"/v1/characters/{char_id}/attributes",
            method="PUT",
            body={"attributes": attributes},
        )

    def quest_action(self, char_id: str, action_type: str, quest_id: str) -> dict[str, Any]:
        return self.api_request(
            f"/v1/characters/{char_id}/quests/actions",
            method="POST",
            body={"type": action_type, "questId": quest_id},
        )

    def claim_achievement(self, char_id: str, achievement_id: str) -> dict[str, Any]:
        return self.api_request(
            f"/v1/characters/{char_id}/achievements/claim",
            method="POST",
            body={"achievementId": achievement_id},
        )

    def use_consumable(self, char_id: str, item_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/characters/{char_id}/consumables/{item_id}", method="POST")

    def equip_item(self, char_id: str, item_id: str) -> dict[str, Any]:
        return self.api_request(
            "/v1/equipment/equip",
            method="POST",
            body={"characterId": char_id, "itemId": item_id},
        )

    def forge_dismantle(self, char_id: str, item_id: str | list[str]) -> dict[str, Any]:
        item_ids = [item_id] if isinstance(item_id, str) else list(item_id)
        return self.api_request(
            f"/v1/characters/{char_id}/forge",
            method="POST",
            body={"action": "dismantle", "itemIds": item_ids},
            idempotent=True,
        )

    def bank_gold(self, char_id: str, direction: str, amount: int) -> dict[str, Any]:
        return self.api_request(
            f"/v1/bank/{char_id}/gold",
            method="POST",
            body={"direction": direction, "amount": amount},
        )

    def bank_move_item(
        self, char_id: str, item_id: str, direction: str, quantity: int = 1
    ) -> dict[str, Any]:
        dir_low = str(direction or "").strip().lower()
        if dir_low not in ("deposit", "withdraw"):
            raise ValueError(f"bank_move_item invalid direction={direction!r}; expected 'deposit' or 'withdraw'")
        qty = int(quantity)
        if qty < 1:
            raise ValueError(f"bank_move_item invalid quantity={qty}; must be >= 1")
        iid = str(item_id or "").strip()
        if not iid:
            raise ValueError("bank_move_item requires non-empty item_id")
        return self.api_request(
            "/v1/inventory/moves",
            method="POST",
            body={
                "characterId": str(char_id),
                "itemId": iid,
                "direction": dir_low,
                "quantity": qty,
            },
            idempotent=True,
        )

    # --- Phase 1B: Dawnglass Market (selling only; purchase is hard-blocked above) ---

    def market_listings(self, char_id: str) -> list[dict[str, Any]]:
        res = self.api_request(f"/v1/market/{char_id}/listings", method="GET")
        return res if isinstance(res, list) else (res.get("listings") or [])

    def market_recoveries(self, char_id: str) -> list[dict[str, Any]]:
        res = self.api_request(f"/v1/market/{char_id}/recoveries", method="GET")
        return res if isinstance(res, list) else (res.get("recoveries") or [])

    def market_collect_recoveries(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/market/{char_id}/collect", method="POST", idempotent=True)

    def market_claim_recovery(self, char_id: str, recovery_id: str) -> dict[str, Any]:
        return self.api_request(
            f"/v1/market/{char_id}/recoveries/{recovery_id}/claim", method="POST", idempotent=True
        )

    def market_events(self, char_id: str) -> list[dict[str, Any]]:
        res = self.api_request(f"/v1/market/{char_id}/events", method="GET")
        return res if isinstance(res, list) else (res.get("events") or [])

    def market_ack_events(self, char_id: str, event_ids: list[str]) -> dict[str, Any]:
        ids = [str(eid) for eid in (event_ids or []) if str(eid).strip()]
        if not ids:
            return {}
        return self.api_request(
            f"/v1/market/{char_id}/events", method="POST", body=ids, idempotent=True
        )

    def market_report(self, char_id: str, page: int = 0) -> dict[str, Any]:
        return self.api_request(f"/v1/market/{char_id}/report?page={int(page)}", method="GET")

    def market_prices(self, char_id: str, definition_id: str) -> dict[str, Any]:
        q = urllib.parse.quote(str(definition_id), safe="")
        return self.api_request(f"/v1/market/{char_id}/prices/{q}", method="GET")

    def market_definition(self, char_id: str, definition_id: str) -> dict[str, Any]:
        q = urllib.parse.quote(str(definition_id), safe="")
        return self.api_request(f"/v1/market/{char_id}?definition={q}", method="GET")

    def market_create_listing(
        self, char_id: str, item_id: str, quantity: int, total_price: int
    ) -> dict[str, Any]:
        iid = str(item_id or "").strip()
        qty = int(quantity)
        total = int(total_price)
        if not iid:
            raise ValueError("market_create_listing requires a non-empty instance item_id")
        if qty not in (1, 10, 100):
            raise ValueError(f"market_create_listing invalid quantity={qty}; must be 1, 10, or 100")
        if total < 1 or total > 2147483647:
            raise ValueError(f"market_create_listing invalid total_price={total}")
        return self.api_request(
            f"/v1/market/{char_id}/listings",
            method="POST",
            body={"itemId": iid, "quantity": qty, "totalPrice": total},
            idempotent=True,
        )

    def market_cancel_listing(self, char_id: str, listing_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/market/{char_id}/listings/{listing_id}", method="DELETE")

    def start_battle(self, char_id: str, encounter_id: Optional[str] = None) -> dict[str, Any]:
        body = {"encounterId": encounter_id} if encounter_id else {}
        return self.api_request(f"/v1/battles/{char_id}/start", method="POST", body=body)

    def get_battle(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/battles/{char_id}")

    def battle_command(self, char_id: str, command: dict[str, Any]) -> dict[str, Any]:
        return self.api_request(f"/v1/battles/{char_id}/commands", method="POST", body=command)

    def get_recipes(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/characters/{char_id}/recipes")

    def craft_recipe(self, char_id: str, recipe_id: str, workshop_id: str, quantity: int = 1) -> dict[str, Any]:
        return self.api_request(
            f"/v1/characters/{char_id}/craft",
            method="POST",
            body={"recipeId": recipe_id, "workshopId": workshop_id, "quantity": quantity},
            idempotent=True,
        )

    def upgrade_spell(self, char_id: str, spell_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/characters/{char_id}/spells/{spell_id}", method="PUT", body={})

    def get_bank(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/bank/{char_id}")

    def get_market_listings(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/market/{char_id}/listings")

    def get_market_prices(self, char_id: str, item_id: str) -> dict[str, Any]:
        import urllib.parse
        return self.api_request(f"/v1/market/{char_id}/prices/{urllib.parse.quote(item_id, safe='')}")

    def create_market_listing(self, char_id: str, payload: dict[str, Any]) -> dict[str, Any]:
        return self.api_request(f"/v1/market/{char_id}/listings", method="POST", body=payload, idempotent=True)

    def collect_market(self, char_id: str) -> dict[str, Any]:
        return self.api_request(f"/v1/market/{char_id}/collect", method="POST")

    # --- Colyseus `world-channel` real-time movement & interaction ---

    def _get_world_channel(self, char_id: str) -> WorldChannelClient:
        if not self._access_token:
            raise RuntimeError("Not authenticated; call login() first")
        ch = self._world_channels.get(char_id)
        if ch is None or ch.access_token != self._access_token:
            if ch is not None:
                ch.close()

            def _sleep_clamped(delay_s: float) -> None:
                clamped = self.scheduler.clamp_delay_to_active_window(delay_s)
                if clamped > 0.0:
                    time.sleep(clamped)

            def _on_mm_retry(attempt: int, max_retries: int, status: int, wait_s: float, _body: str) -> None:
                self.logger.emit(
                    "colyseus_matchmake_retry",
                    level="WARN",
                    char_id=char_id,
                    status=status,
                    attempt=attempt,
                    max_retries=max_retries,
                    wait_s=round(wait_s, 2),
                )

            def _on_mm_recovered(attempt: int, max_retries: int, last_status: int) -> None:
                self.logger.emit(
                    "colyseus_matchmake_recovered",
                    level="INFO",
                    char_id=char_id,
                    last_status=last_status,
                    attempt=attempt,
                    max_retries=max_retries,
                )

            ch = WorldChannelClient(
                base_url=self.config.base_url,
                access_token=self._access_token,
                character_id=char_id,
                compact_snapshots=False,
                sleep_fn=_sleep_clamped,
                should_continue_fn=self.scheduler.is_within_active_hours,
                on_matchmake_retry=_on_mm_retry,
                on_matchmake_recovered=_on_mm_recovered,
            )
            self._world_channels[char_id] = ch
        if not ch.is_connected:
            ch.connect()
            self.logger.emit("world_channel_connected", char_id=char_id)
        return ch

    def _record_movement_cooldown(self, char_id: str, char_obj: Optional[dict[str, Any]]) -> float:
        """Record movementReadyAt from character snapshot and return remaining seconds."""
        if not isinstance(char_obj, dict):
            return 0.0
        ready_raw = char_obj.get("movementReadyAt")
        rem_raw = char_obj.get("movementRemainingMs")
        if ready_raw is None and rem_raw is None:
            return 0.0
        now_ms = int(time.time() * 1000)
        if ready_raw is not None and int(ready_raw) > 0:
            ready_ms = int(ready_raw)
            rem_ms = max(0, ready_ms - now_ms)
        elif rem_raw is not None:
            rem_ms = max(0, int(rem_raw))
            ready_ms = now_ms + rem_ms if rem_ms > 0 else 0
        else:
            ready_ms = 0
            rem_ms = 0
        self._last_movement_ready_at_ms[char_id] = ready_ms
        return rem_ms / 1000.0

    def wait_movement_ready(self, char_id: str, extra_jitter_s: float = 0.12) -> float:
        """Sleep until any active movement cooldown expires (respects movementReadyAt)."""
        ready_ms = self._last_movement_ready_at_ms.get(char_id, 0)
        now_ms = int(time.time() * 1000)
        rem_s = max(0.0, (ready_ms - now_ms) / 1000.0)
        if rem_s > 0:
            wait_s = rem_s + max(0.0, extra_jitter_s)
            time.sleep(wait_s)
            self._last_movement_ready_at_ms[char_id] = 0
            return wait_s
        if ready_ms > 0:
            self._last_movement_ready_at_ms[char_id] = 0
        return 0.0

    def get_latest_map_encounters(self, char_id: str, map_id: str) -> Optional[list[dict[str, Any]]]:
        """Return latest real-time roaming encounters pushed via Colyseus `world.encounters`, if available."""
        ch = self._world_channels.get(char_id)
        if ch is None:
            return None
        latest = getattr(ch, "latest_encounters", None)
        if isinstance(latest, dict) and map_id in latest:
            return list(latest[map_id])
        return None

    def get_latest_map_resources(self, char_id: str, map_id: str) -> dict[str, int]:
        """Return latest real-time resource node readyAt (epoch ms) pushed via Colyseus `world.resources`."""
        ch = self._world_channels.get(char_id)
        if ch is None:
            return {}
        latest = getattr(ch, "latest_resources", None)
        if isinstance(latest, dict) and map_id in latest and isinstance(latest[map_id], dict):
            out: dict[str, int] = {}
            for k, v in latest[map_id].items():
                try:
                    out[str(k)] = int(v or 0)
                except (TypeError, ValueError):
                    continue
            return out
        return {}

    def get_latest_encounter_group(
        self,
        char_id: str,
        map_id: str,
        encounter_id: str,
        snap: Optional[dict[str, Any]] = None,
    ) -> Optional[dict[str, Any]]:
        """Look up latest state/position of `encounter_id` from Colyseus push cache or world snapshot."""
        pushed = self.get_latest_map_encounters(char_id, map_id)
        if pushed is not None:
            for g in pushed:
                if str(g.get("id") or "") == encounter_id:
                    return dict(g)
        if isinstance(snap, dict):
            ch_obj = snap.get("character") if isinstance(snap.get("character"), dict) else {}
            groups = (ch_obj.get("adventureQuest") or {}).get("encounterGroups") or []
            for g in groups:
                if str(g.get("id") or "") == encounter_id and (not map_id or g.get("mapId") == map_id):
                    return dict(g)
        return None

    def world_command(self, char_id: str, command: dict[str, Any], max_retries: int = 3) -> dict[str, Any]:
        """Execute a `world.command` over Colyseus with automatic cooldown wait & reconnect."""
        last_err: Optional[Exception] = None
        for attempt in range(max_retries):
            self.wait_movement_ready(char_id)
            ch = self._get_world_channel(char_id)
            try:
                snap = ch.send_world_command(command)
                self._record_movement_cooldown(char_id, snap.get("character"))
                self.wait_movement_ready(char_id, extra_jitter_s=0.12)
                return snap
            except ColyseusCommandError as exc:
                last_err = exc
                msg_low = str(exc).lower()
                if any(tok in msg_low for tok in ("moving", "cooldown", "wait", "busy", "in progress", "still")):
                    wait_s = min(3.5, 0.8 * (attempt + 1))
                    self.logger.emit(
                        "world_command_cooldown_wait",
                        level="INFO",
                        char_id=char_id,
                        cmd_type=command.get("type"),
                        attempt=attempt + 1,
                        max_retries=max_retries,
                        wait_s=wait_s,
                        error=str(exc),
                    )
                    time.sleep(wait_s)
                    continue
                raise
            except Exception as exc:
                last_err = exc
                ch.close()
                self._world_channels.pop(char_id, None)
                msg_low = str(exc).lower()
                if ("401" in msg_low or "unauthorized" in msg_low or "bad token" in msg_low) and attempt == 0:
                    self.logger.emit("world_channel_auth_refresh", level="WARN", char_id=char_id, error=str(exc))
                    self.refresh_auth()
                    continue
                # Reconnect on transport drop / desync
                if attempt + 1 < max_retries:
                    time.sleep(0.75 * (attempt + 1))
                    continue
                raise
        raise last_err or RuntimeError("world_command failed")

    def world_move(self, char_id: str, x: int, y: int) -> dict[str, Any]:
        """Walk character to `{x, y}` on the current map via `world.move`."""
        return self.world_command(char_id, {"type": "world.move", "destination": {"x": int(x), "y": int(y)}})

    def world_interact(self, char_id: str, entity_id: str) -> dict[str, Any]:
        """Interact with an entity (transition/NPC/encounter/fountain/lantern/resource)."""
        return self.world_command(char_id, {"type": "world.interact", "entityId": str(entity_id)})

    def enter_dungeon(self, char_id: str, dungeon_id: str) -> dict[str, Any]:
        """Enter a dungeon via its world.command (spends one key server-side)."""
        cmds = {
            "rootglass": "world.enter_rootglass",
            "amberheart": "world.enter_amberheart",
            "crownless": "world.enter_crownless",
        }
        key = str(dungeon_id or "").strip().lower()
        if key not in cmds:
            raise ValueError(f"Unknown dungeon_id={dungeon_id!r}; expected one of {sorted(cmds)}")
        return self.world_command(char_id, {"type": cmds[key]})

    def leave_dungeon(self, char_id: str) -> dict[str, Any]:
        """Leave the current dungeon (0 Energy; key is not refunded)."""
        return self.world_command(char_id, {"type": "world.leave_dungeon"})

    @staticmethod
    def is_no_path_error(exc: Exception) -> bool:
        """Return True if an exception indicates a map path/reachability failure."""
        msg_low = str(exc).lower()
        return any(
            tok in msg_low
            for tok in (
                "no path reaches",
                "no path",
                "no free cell reaches",
                "unreachable",
                "cannot reach",
            )
        )

    @staticmethod
    def is_entity_not_on_map_error(exc: Exception) -> bool:
        """Return True if a ColyseusCommandError indicates the target entity is not on this map."""
        if not isinstance(exc, ColyseusCommandError):
            return False
        msg_low = str(exc).lower()
        return any(
            tok in msg_low
            for tok in (
                "not present on this map",
                "not on this map",
                "not found on this map",
                "does not exist on this map",
            )
        )

    @staticmethod
    def _extract_character_dict(payload: Any) -> Optional[dict[str, Any]]:
        """Extract character dict from either a character payload or a world snapshot dict."""
        if not isinstance(payload, dict):
            return None
        nested = payload.get("character")
        if isinstance(nested, dict) and ("currentMapId" in nested or "id" in nested):
            return dict(nested)
        if "currentMapId" in payload or "id" in payload:
            return dict(payload)
        return None

    @staticmethod
    def _build_recovered_travel_snapshot(
        char_id: str,
        refreshed_char: dict[str, Any],
        *,
        expected_map: str,
        fallback_pos: Optional[dict[str, Any]] = None,
        world_snap: Optional[dict[str, Any]] = None,
    ) -> dict[str, Any]:
        """Build a world-snapshot-compatible dict from a refreshed character after a map-transition race."""
        char_copy = dict(refreshed_char)
        char_copy.setdefault("id", char_id)
        char_copy.setdefault("currentMapId", expected_map)
        pos = char_copy.get("position")
        if not (isinstance(pos, dict) and "x" in pos and "y" in pos):
            if isinstance(fallback_pos, dict) and "x" in fallback_pos and "y" in fallback_pos:
                char_copy["position"] = {"x": int(fallback_pos["x"]), "y": int(fallback_pos["y"])}
            else:
                char_copy.setdefault("position", {})
        open_battles = (
            list(world_snap.get("openBattles") or [])
            if isinstance(world_snap, dict)
            else []
        )
        adv_entities = (
            list(world_snap.get("adventureEntities") or [])
            if isinstance(world_snap, dict)
            else []
        )
        return {
            "character": char_copy,
            "openBattles": open_battles,
            "adventureEntities": adv_entities,
        }

    @staticmethod
    def _bfs_reachable_grid(
        start_xy: tuple[int, int],
        *,
        map_width: int,
        map_height: int,
        blocked: set[tuple[int, int]],
        blocked_edges: Optional[set[tuple[int, int, int, int]]] = None,
    ) -> dict[tuple[int, int], int]:
        from collections import deque

        sx, sy = start_xy
        if not (0 <= sx < map_width and 0 <= sy < map_height):
            return {}
        edges = blocked_edges or set()
        dist: dict[tuple[int, int], int] = {(sx, sy): 0}
        q: deque[tuple[int, int]] = deque([(sx, sy)])
        while q:
            cx, cy = q.popleft()
            cd = dist[(cx, cy)]
            for nx, ny in ((cx + 1, cy), (cx, cy + 1), (cx - 1, cy), (cx, cy - 1)):
                if not (0 <= nx < map_width and 0 <= ny < map_height):
                    continue
                if (nx, ny) in dist or (nx, ny) in blocked:
                    continue
                if edges and (cx, cy, nx, ny) in edges:
                    continue
                dist[(nx, ny)] = cd + 1
                q.append((nx, ny))
        return dist

    @classmethod
    def _plan_move_candidates(
        cls,
        target_pos: dict[str, Any],
        *,
        current_pos: Optional[dict[str, Any]] = None,
        adjacent: bool = False,
        map_width: int = 24,
        map_height: int = 24,
        blocked_positions: Optional[set[tuple[int, int]]] = None,
        blocked_edges: Optional[set[tuple[int, int, int, int]]] = None,
        force_move: bool = False,
    ) -> tuple[bool, list[tuple[int, int]]]:
        """Compute `(already_there, ordered_reachable_candidates)` using grid BFS walkability.

        Never returns blocked or BFS-unreachable tiles when `current_pos` is known.
        """
        tx, ty = int(target_pos["x"]), int(target_pos["y"])
        cx = int(current_pos["x"]) if current_pos and "x" in current_pos else None
        cy = int(current_pos["y"]) if current_pos and "y" in current_pos else None
        blocked = set(blocked_positions or ())

        free_neighbors = [
            (nx, ny)
            for nx, ny in ((tx, ty - 1), (tx + 1, ty), (tx, ty + 1), (tx - 1, ty))
            if 0 <= nx < map_width and 0 <= ny < map_height and (nx, ny) not in blocked
        ]
        target_valid = (0 <= tx < map_width and 0 <= ty < map_height and (tx, ty) not in blocked)

        if adjacent:
            raw_candidates = list(free_neighbors)
            already_there = (
                not force_move
                and cx is not None
                and cy is not None
                and (abs(cx - tx) + abs(cy - ty) == 1)
                and ((cx, cy) not in blocked)
            )
        elif not target_valid:
            # Mirrors frontend `Gn()`: avoid moving onto blocked/resource-occupied tile, use free orthogonal neighbor
            raw_candidates = list(free_neighbors)
            already_there = (
                not force_move
                and cx is not None
                and cy is not None
                and (abs(cx - tx) + abs(cy - ty) == 1)
                and ((cx, cy) not in blocked)
            )
        else:
            raw_candidates = [(tx, ty)] + list(free_neighbors)
            already_there = (
                not force_move
                and cx is not None
                and cy is not None
                and (cx == tx and cy == ty)
            )

        if cx is not None and cy is not None:
            reach = cls._bfs_reachable_grid(
                (cx, cy),
                map_width=map_width,
                map_height=map_height,
                blocked=blocked,
                blocked_edges=blocked_edges,
            )
            reachable = [pt for pt in raw_candidates if pt in reach]
            if not adjacent and target_valid and (tx, ty) in reachable:
                others = sorted(
                    [pt for pt in reachable if pt != (tx, ty)],
                    key=lambda pt: (reach[pt], pt[1], pt[0]),
                )
                candidates = [(tx, ty)] + others
            else:
                candidates = sorted(reachable, key=lambda pt: (reach[pt], pt[1], pt[0]))
        else:
            candidates = raw_candidates

        return already_there, candidates

    def approach_and_interact(
        self,
        char_id: str,
        entity_id: str,
        entity_pos: dict[str, Any],
        *,
        adjacent: bool = False,
        current_pos: Optional[dict[str, Any]] = None,
        map_width: int = 24,
        map_height: int = 24,
        interact_delay_multiplier: float = 0.35,
        blocked_positions: Optional[set[tuple[int, int]]] = None,
        blocked_edges: Optional[set[tuple[int, int, int, int]]] = None,
        force_move: bool = False,
        max_move_attempts: int = 4,
        allow_interact_if_close: bool = True,
    ) -> dict[str, Any]:
        """Move onto (or orthogonally adjacent to) `entity_pos` via BFS-reachable tiles, then `world.interact(entity_id)`."""
        tx, ty = int(entity_pos["x"]), int(entity_pos["y"])
        cx = int(current_pos["x"]) if current_pos and "x" in current_pos else None
        cy = int(current_pos["y"]) if current_pos and "y" in current_pos else None

        already_there, candidates = self._plan_move_candidates(
            entity_pos,
            current_pos=current_pos,
            adjacent=adjacent,
            map_width=map_width,
            map_height=map_height,
            blocked_positions=blocked_positions,
            blocked_edges=blocked_edges,
            force_move=force_move,
        )

        self.wait_movement_ready(char_id)

        if not already_there:
            moved = False
            last_move_err: Optional[Exception] = None
            tried_cells: set[tuple[int, int]] = set()
            attempts = 0
            limit = max(1, int(max_move_attempts))
            for cand_x, cand_y in candidates:
                if (cand_x, cand_y) in tried_cells:
                    continue
                if not force_move and cx is not None and cy is not None and cand_x == cx and cand_y == cy:
                    moved = True
                    break
                if attempts >= limit:
                    break
                tried_cells.add((cand_x, cand_y))
                attempts += 1
                try:
                    move_snap = self.world_move(char_id, cand_x, cand_y)
                    if isinstance(move_snap, dict):
                        self._record_movement_cooldown(char_id, move_snap.get("character"))
                        self.wait_movement_ready(char_id)
                        actual = (move_snap.get("character") or {}).get("position")
                        if isinstance(actual, dict) and "x" in actual and "y" in actual:
                            ax, ay = int(actual["x"]), int(actual["y"])
                            cx, cy = ax, ay
                            dist_to_target = abs(ax - tx) + abs(ay - ty)
                            ok_dist = (dist_to_target == 1) if adjacent else (dist_to_target <= 1)
                            if not ok_dist:
                                continue
                    moved = True
                    break
                except ColyseusCommandError as exc:
                    last_move_err = exc
                    if self.is_no_path_error(exc):
                        self.logger.emit(
                            "world_move_candidate_no_path",
                            level="WARN",
                            char_id=char_id,
                            entity_id=entity_id,
                            candidate={"x": cand_x, "y": cand_y},
                            target={"x": tx, "y": ty},
                            attempt=attempts,
                            error=str(exc),
                        )
                    continue
            if not moved:
                # If already standing adjacent/on-tile despite move errors, try direct interact if allowed
                close_enough = (
                    allow_interact_if_close
                    and cx is not None
                    and cy is not None
                    and ((abs(cx - tx) + abs(cy - ty) == 1) if adjacent else (abs(cx - tx) + abs(cy - ty) <= 1))
                )
                if not close_enough:
                    if last_move_err is not None:
                        raise last_move_err
                    raise ColyseusCommandError("No path reaches that cell.")

        if interact_delay_multiplier > 0:
            self.scheduler.sleep_human(multiplier=interact_delay_multiplier)
        self.wait_movement_ready(char_id)
        snap = self.world_interact(char_id, entity_id)
        if isinstance(snap, dict):
            self._record_movement_cooldown(char_id, snap.get("character"))
            self.wait_movement_ready(char_id)
        return snap

    def move_to_position(
        self,
        char_id: str,
        pos: dict[str, Any],
        *,
        adjacent: bool = False,
        current_pos: Optional[dict[str, Any]] = None,
        map_width: int = 24,
        map_height: int = 24,
        blocked_positions: Optional[set[tuple[int, int]]] = None,
        blocked_edges: Optional[set[tuple[int, int, int, int]]] = None,
        force_move: bool = False,
        max_move_attempts: int = 5,
    ) -> dict[str, Any]:
        """Walk to a map position (or an adjacent tile) via BFS-reachable tiles without interacting.

        Used for workshop/service approaches where the frontend only calls world.move.
        """
        if not isinstance(pos, dict) or "x" not in pos or "y" not in pos:
            raise ValueError(f"Invalid target position for move_to_position: {pos!r}")
        tx, ty = int(pos["x"]), int(pos["y"])
        cx = int(current_pos["x"]) if current_pos and "x" in current_pos else None
        cy = int(current_pos["y"]) if current_pos and "y" in current_pos else None

        already_there, candidates = self._plan_move_candidates(
            pos,
            current_pos=current_pos,
            adjacent=adjacent,
            map_width=map_width,
            map_height=map_height,
            blocked_positions=blocked_positions,
            blocked_edges=blocked_edges,
            force_move=force_move,
        )

        self.wait_movement_ready(char_id)
        if already_there:
            return {"character": {"position": {"x": cx, "y": cy}}}

        if not candidates:
            raise ColyseusCommandError("No path reaches that cell.")

        last_err: Optional[Exception] = None
        tried_cells: set[tuple[int, int]] = set()
        attempts = 0
        limit = max(1, int(max_move_attempts))
        for cand_x, cand_y in candidates:
            if (cand_x, cand_y) in tried_cells:
                continue
            if not force_move and cx is not None and cy is not None and cand_x == cx and cand_y == cy:
                ok_cur = (abs(cx - tx) + abs(cy - ty) == 1) if adjacent else (abs(cx - tx) + abs(cy - ty) <= 1)
                if ok_cur:
                    return {"character": {"position": {"x": cx, "y": cy}}}
            if attempts >= limit:
                break
            tried_cells.add((cand_x, cand_y))
            attempts += 1
            try:
                snap = self.world_move(char_id, cand_x, cand_y)
                actual = (snap.get("character") or {}).get("position") if isinstance(snap, dict) else None
                if isinstance(actual, dict) and "x" in actual and "y" in actual:
                    ax, ay = int(actual["x"]), int(actual["y"])
                    ok = (abs(ax - tx) + abs(ay - ty) == 1) if adjacent else (abs(ax - tx) + abs(ay - ty) <= 1)
                    if not ok:
                        cx, cy = ax, ay
                        continue
                return snap
            except ColyseusCommandError as exc:
                last_err = exc
                continue
        if last_err is not None:
            raise last_err
        raise RuntimeError(f"Failed to arrive at position ({tx},{ty}) (last_pos=({cx},{cy}))")

    def _execute_travel_hop(
        self,
        char_id: str,
        hop_from: str,
        hop_to: str,
        exit_def: dict[str, Any],
        *,
        current_pos: Optional[dict[str, Any]],
        map_width: int,
        map_height: int,
        blocked_positions: Optional[set[tuple[int, int]]],
        blocked_edges: Optional[set[tuple[int, int, int, int]]],
        fallback_dest_pos: Optional[dict[str, Any]] = None,
        max_interact_retries: int = 2,
    ) -> tuple[dict[str, Any], bool]:
        """Execute a single map exit hop with recovery for map-transition/reconnect races.

        If `world.interact` raises a `ColyseusCommandError` indicating the exit entity is no
        longer on the current map (e.g. `That memory is not present on this map.` after a
        reconnect replayed an interact that already transitioned the character server-side):
        - Refresh via `get_character(char_id)`.
        - If `currentMapId == hop_to`, synthesize a compatible world snapshot and treat the hop
          as succeeded without logging WARN or raising.
        - If still on `hop_from`, refresh position/world/channel and retry interact boundedly
          (at most `max_interact_retries` times with short backoff) before re-raising.
        - All other errors (`No path reaches that cell.`, HTTP 403/422, etc.) re-raise untouched.
        """
        pos = exit_def["position"]
        exit_id = str(exit_def["id"])
        cur_pos = current_pos
        limit = max(0, int(max_interact_retries))

        for attempt in range(limit + 1):
            try:
                snap = self.approach_and_interact(
                    char_id,
                    exit_id,
                    pos,
                    adjacent=False,
                    current_pos=cur_pos,
                    map_width=map_width,
                    map_height=map_height,
                    blocked_positions=blocked_positions,
                    blocked_edges=blocked_edges,
                )
                return snap, False
            except ColyseusCommandError as exc:
                if not self.is_entity_not_on_map_error(exc):
                    raise
                try:
                    refreshed_raw = self.get_character(char_id)
                except Exception:
                    raise exc
                refreshed_char = self._extract_character_dict(refreshed_raw)
                refreshed_map = str((refreshed_char or {}).get("currentMapId") or "")
                if refreshed_char is not None and refreshed_map == hop_to:
                    self._record_movement_cooldown(char_id, refreshed_char)
                    self.wait_movement_ready(char_id)
                    recovered = self._build_recovered_travel_snapshot(
                        char_id,
                        refreshed_char,
                        expected_map=hop_to,
                        fallback_pos=fallback_dest_pos,
                    )
                    return recovered, True
                if refreshed_map == hop_from and attempt < limit:
                    if refreshed_char is not None:
                        rpos = refreshed_char.get("position")
                        if isinstance(rpos, dict) and "x" in rpos and "y" in rpos:
                            cur_pos = rpos
                        self._record_movement_cooldown(char_id, refreshed_char)
                    stale_ch = self._world_channels.pop(char_id, None)
                    if stale_ch is not None:
                        try:
                            stale_ch.close()
                        except Exception:
                            pass
                    world_snap = None
                    if self._access_token or "get_world" in self.__dict__:
                        try:
                            world_snap = self.get_world(char_id)
                        except Exception:
                            world_snap = None
                    w_char = self._extract_character_dict(world_snap)
                    if w_char is not None:
                        w_map = str(w_char.get("currentMapId") or "")
                        if w_map == hop_to:
                            self._record_movement_cooldown(char_id, w_char)
                            self.wait_movement_ready(char_id)
                            recovered = self._build_recovered_travel_snapshot(
                                char_id,
                                w_char,
                                expected_map=hop_to,
                                fallback_pos=fallback_dest_pos,
                                world_snap=world_snap if isinstance(world_snap, dict) else None,
                            )
                            return recovered, True
                        w_pos = w_char.get("position")
                        if w_map == hop_from and isinstance(w_pos, dict) and "x" in w_pos and "y" in w_pos:
                            cur_pos = w_pos
                    self.logger.emit(
                        "map_travel_interact_retry",
                        level="INFO",
                        char_id=char_id,
                        from_map=hop_from,
                        to_map=hop_to,
                        exit_id=exit_id,
                        attempt=attempt + 1,
                        max_retries=limit,
                        error=str(exc)[:200],
                    )
                    self.scheduler.sleep_human(multiplier=0.25 * (attempt + 1))
                    continue
                raise

        raise RuntimeError(f"Failed travel hop {hop_from}->{hop_to} via {exit_id}")

    def travel_to_map(
        self,
        char_id: str,
        current_map: str,
        target_map: str,
        catalog: Any,
        *,
        current_pos: Optional[dict[str, Any]] = None,
        on_hop: Optional[Any] = None,
        goal_pos: Optional[dict[str, Any]] = None,
        goal_adjacent: bool = False,
    ) -> dict[str, Any]:
        """Travel hop-by-hop along cell-connectivity-aware BFS map route using exit transitions."""
        if current_map == target_map and goal_pos is None:
            return {"character": {"currentMapId": current_map, "position": current_pos or {}}, "hops": 0}

        hops_plan: Optional[list[dict[str, Any]]] = None
        route_fn = getattr(catalog, "shortest_map_route", None)
        if callable(route_fn):
            hops_plan = route_fn(
                current_map,
                target_map,
                start_pos=current_pos,
                goal_pos=goal_pos,
                adjacent=goal_adjacent,
            )

        if hops_plan is None:
            if current_map == target_map:
                raise RuntimeError(f"No reachable route from {current_map} {current_pos} to {goal_pos}")
            path = catalog.shortest_map_path(current_map, target_map)
            if len(path) < 2:
                raise RuntimeError(f"No map path found from {current_map} to {target_map}")
            hops_plan = []
            for hop_from, hop_to in zip(path, path[1:]):
                mdef = catalog.maps.get(hop_from) or {}
                ex = next((e for e in mdef.get("exits", []) if e.get("destinationMapId") == hop_to), None)
                if not ex:
                    raise RuntimeError(f"No exit entity on {hop_from} leading to {hop_to}")
                hops_plan.append({"from_map": hop_from, "to_map": hop_to, "exit": ex})

        if not hops_plan:
            return {"character": {"currentMapId": current_map, "position": current_pos or {}}, "hops": 0}

        cur_pos = current_pos
        last_snap: dict[str, Any] = {}
        hops_done = 0
        blocked_fn = getattr(catalog, "map_blocked_cells", None)
        edges_fn = getattr(catalog, "map_blocked_edges", None)
        for idx, hop in enumerate(hops_plan):
            hop_from = str(hop["from_map"])
            hop_to = str(hop["to_map"])
            ex = hop["exit"]
            mdef = catalog.maps.get(hop_from) or {}
            pos = ex["position"]
            b_cells = blocked_fn(hop_from, include_resources=True) if callable(blocked_fn) else None
            b_edges = edges_fn(hop_from) if callable(edges_fn) else None
            # Ensure the exit tile itself is never marked blocked
            if b_cells is not None and isinstance(pos, dict) and "x" in pos and "y" in pos:
                b_cells.discard((int(pos["x"]), int(pos["y"])))
            fallback_dest_pos = (
                hop.get("dest_pos")
                or ex.get("destinationPosition")
                or (catalog.maps.get(hop_to) or {}).get("spawn")
            )
            raw_snap, recovered_from_race = self._execute_travel_hop(
                char_id,
                hop_from,
                hop_to,
                ex,
                current_pos=cur_pos,
                map_width=int(mdef.get("width", 24)),
                map_height=int(mdef.get("height", 24)),
                blocked_positions=b_cells,
                blocked_edges=b_edges,
                fallback_dest_pos=fallback_dest_pos,
            )
            last_snap = dict(raw_snap) if isinstance(raw_snap, dict) else {}
            if not isinstance(last_snap.get("character"), dict):
                last_snap["character"] = {}
            last_snap.setdefault("openBattles", [])
            last_snap.setdefault("adventureEntities", [])
            hops_done += 1
            ch = last_snap["character"]
            cur_pos = ch.get("position")
            new_map = ch.get("currentMapId")
            emit_extra: dict[str, Any] = {}
            if recovered_from_race:
                emit_extra["recovered_from_race"] = True
            self.logger.emit(
                "map_traveled",
                char_id=char_id,
                from_map=hop_from,
                to_map=new_map,
                exit_id=ex["id"],
                hops_done=hops_done,
                **emit_extra,
            )
            if on_hop is not None:
                on_hop(last_snap)
            if new_map != hop_to:
                raise RuntimeError(f"Expected map {hop_to} after exit {ex['id']}, got {new_map}")
            if idx + 1 < len(hops_plan):
                self.scheduler.sleep_human(multiplier=0.5)
        last_snap["hops"] = hops_done
        return last_snap
