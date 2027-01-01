"""Strict SIWE (EIP-4361) wallet authentication for DawnGlass (off-chain only).

Security & Phase-1 guarantees:
- NEVER sends on-chain transactions, approvals, or typed-data orders.
- STRICTLY validates canonical SIWE message (domain, URI, address, chainId=57073,
  nonce == challengeId, auth-only statement, Issued At, Expiration Time) before signing.
- Refuses to sign any unknown, malformed, expired, or non-dawnglass.online message.
- NEVER logs or prints private keys, signatures, or access tokens.
- Enforces 0600 permissions on private key and session token files.
- Uses eth_account when installed, falling back to verified pure-Python Keccak-256 +
  RFC6979 secp256k1 EIP-191 personal_sign (zero external runtime dependencies).
"""
from __future__ import annotations

import datetime
import hashlib
import hmac
import json
import os
import re
import stat
import urllib.error
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Optional


EXPECTED_DOMAIN = "dawnglass.online"
EXPECTED_URI = "https://dawnglass.online"
EXPECTED_CHAIN_ID = 57073  # Ink Mainnet
DEFAULT_PROGRESS_HEADER = "1-2c61eb91"
USER_AGENT = (
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

# Forbidden keywords in SIWE statement to prevent signing disguised tx/approval/order prompts
FORBIDDEN_STATEMENT_PATTERNS = (
    re.compile(r"\bapprove\b", re.I),
    re.compile(r"\btransfer\b", re.I),
    re.compile(r"\bpermit\b", re.I),
    re.compile(r"\bsetapprovalforall\b", re.I),
    re.compile(r"\border\b", re.I),
    re.compile(r"\bwithdraw\b", re.I),
    re.compile(r"\bsend\s+eth\b", re.I),
    re.compile(r"\bdeposit\b", re.I),
)

ALLOWED_STATEMENT_RE = re.compile(
    r"^(Sign in to|Sign up (?:for|to)|Create (?:a(?: new)?|your)|Register (?:a(?: new)?|your|for)?|Link this wallet to)\s+Dawnglass\b.*No transaction or gas fees\.$",
    re.I,
)


class SIWEValidationError(ValueError):
    """Raised when a server challenge fails strict DawnGlass SIWE verification."""


class WalletTurnstileRegistrationBlocker(RuntimeError):
    """Raised when wallet is unlinked and creating a new account requires Cloudflare Turnstile."""


@dataclass(frozen=True)
class ParsedSIWE:
    domain: str
    address: str
    statement: str
    uri: str
    version: str
    chain_id: int
    nonce: str
    issued_at: datetime.datetime
    expiration_time: datetime.datetime


# ---------------------------------------------------------------------------
# Pure-Python Keccak-256 (Ethereum padding 0x01) + RFC6979 secp256k1 EIP-191
# ---------------------------------------------------------------------------

_KECCAK_RC = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)

_KECCAK_ROT = (
    (0, 36, 3, 41, 18),
    (1, 44, 10, 45, 2),
    (62, 6, 43, 15, 61),
    (28, 55, 25, 21, 56),
    (27, 20, 39, 8, 14),
)

_MASK64 = (1 << 64) - 1


def _rotl64(val: int, shift: int) -> int:
    return ((val << shift) | (val >> (64 - shift))) & _MASK64


def _keccak_f1600(state: list[int]) -> None:
    for rc in _KECCAK_RC:
        # Theta
        c = [state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20] for x in range(5)]
        d = [c[(x - 1) % 5] ^ _rotl64(c[(x + 1) % 5], 1) for x in range(5)]
        for x in range(5):
            dx = d[x]
            for y in range(5):
                state[x + 5 * y] ^= dx
        # Rho & Pi
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                b[y + 5 * ((2 * x + 3 * y) % 5)] = _rotl64(state[x + 5 * y], _KECCAK_ROT[x][y])
        # Chi
        for y in range(5):
            row = 5 * y
            for x in range(5):
                state[row + x] = b[row + x] ^ ((~b[row + ((x + 1) % 5)] & _MASK64) & b[row + ((x + 2) % 5)])
        # Iota
        state[0] ^= rc


def keccak256(data: bytes) -> bytes:
    """Ethereum Keccak-256 (original Keccak padding 0x01, NOT NIST SHA3-256)."""
    rate = 136  # 1088 bits
    state = [0] * 25
    # Pad with 0x01 ... 0x80
    pad_len = rate - (len(data) % rate)
    padded = bytearray(data)
    padded.append(0x01)
    padded.extend(b"\x00" * (pad_len - 1))
    padded[-1] |= 0x80

    for offset in range(0, len(padded), rate):
        block = padded[offset : offset + rate]
        for i in range(rate // 8):
            state[i] ^= int.from_bytes(block[8 * i : 8 * (i + 1)], "little")
        _keccak_f1600(state)

    out = bytearray()
    for i in range(4):
        out.extend(state[i].to_bytes(8, "little"))
    return bytes(out)


# secp256k1 curve parameters
_SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
_SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
_SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
_SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
_SECP_G = (_SECP_GX, _SECP_GY)


def _point_add(
    p1: Optional[tuple[int, int]],
    p2: Optional[tuple[int, int]],
) -> Optional[tuple[int, int]]:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % _SECP_P == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, _SECP_P) % _SECP_P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, _SECP_P) % _SECP_P
    x3 = (lam * lam - x1 - x2) % _SECP_P
    y3 = (lam * (x1 - x3) - y1) % _SECP_P
    return (x3, y3)


def _point_mul(k: int, point: tuple[int, int] = _SECP_G) -> Optional[tuple[int, int]]:
    result: Optional[tuple[int, int]] = None
    addend: Optional[tuple[int, int]] = point
    while k > 0:
        if k & 1:
            result = _point_add(result, addend)
        addend = _point_add(addend, addend)
        k >>= 1
    return result


def _rfc6979_k(priv_int: int, msg_hash: bytes) -> int:
    """RFC 6979 deterministic k generation with SHA-256 for secp256k1."""
    x = priv_int.to_bytes(32, "big")
    h1_int = int.from_bytes(msg_hash, "big")
    if h1_int >= _SECP_N:
        h1_int -= _SECP_N
    h1 = h1_int.to_bytes(32, "big")

    v = b"\x01" * 32
    k = b"\x00" * 32
    k = hmac.new(k, v + b"\x00" + x + h1, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    k = hmac.new(k, v + b"\x01" + x + h1, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()

    while True:
        v = hmac.new(k, v, hashlib.sha256).digest()
        cand = int.from_bytes(v, "big")
        if 1 <= cand < _SECP_N:
            return cand
        k = hmac.new(k, v + b"\x00", hashlib.sha256).digest()
        v = hmac.new(k, v, hashlib.sha256).digest()


def to_checksum_address(addr: str) -> str:
    clean = addr.strip()
    if clean.startswith(("0x", "0X")):
        clean = clean[2:]
    if len(clean) != 40 or not all(c in "0123456789abcdefABCDEF" for c in clean):
        raise ValueError("Invalid Ethereum address format")
    low = clean.lower()
    h = keccak256(low.encode("ascii")).hex()
    return "0x" + "".join(
        ch.upper() if int(h[i], 16) >= 8 else ch
        for i, ch in enumerate(low)
    )


def _normalize_private_key_bytes(private_key_hex: str) -> bytes:
    s = private_key_hex.strip()
    if s.startswith(("0x", "0X")):
        s = s[2:]
    if len(s) != 64:
        raise ValueError("Private key must be 32 bytes (64 hex chars)")
    raw = bytes.fromhex(s)
    val = int.from_bytes(raw, "big")
    if not (1 <= val < _SECP_N):
        raise ValueError("Private key scalar out of secp256k1 range")
    return raw


def derive_address(private_key_hex: str) -> str:
    """Derive EIP-55 checksummed Ethereum address from a hex private key."""
    try:
        from eth_account import Account  # type: ignore
        return Account.from_key(private_key_hex.strip()).address
    except ImportError:
        pass
    raw = _normalize_private_key_bytes(private_key_hex)
    pub = _point_mul(int.from_bytes(raw, "big"))
    assert pub is not None
    pub_bytes = pub[0].to_bytes(32, "big") + pub[1].to_bytes(32, "big")
    addr_hex = keccak256(pub_bytes)[12:].hex()
    return to_checksum_address(addr_hex)


def sign_eip191_message(private_key_hex: str, message: str) -> str:
    """Sign a UTF-8 string using Ethereum personal_sign (EIP-191).

    Uses eth_account.Account.sign_message if installed, otherwise pure-Python
    Keccak-256 + RFC6979 secp256k1 with canonical low-S and v in {27, 28}.
    """
    try:
        from eth_account import Account  # type: ignore
        from eth_account.messages import encode_defunct  # type: ignore

        signed = Account.sign_message(encode_defunct(text=message), private_key=private_key_hex.strip())
        sig_hex = signed.signature.hex()
        return sig_hex if sig_hex.startswith("0x") else "0x" + sig_hex
    except ImportError:
        pass

    raw = _normalize_private_key_bytes(private_key_hex)
    priv_int = int.from_bytes(raw, "big")
    msg_bytes = message.encode("utf-8")
    prefix = f"\x19Ethereum Signed Message:\n{len(msg_bytes)}".encode("ascii")
    digest = keccak256(prefix + msg_bytes)
    z = int.from_bytes(digest, "big")

    k = _rfc6979_k(priv_int, digest)
    pt = _point_mul(k)
    assert pt is not None
    rx, ry = pt
    r = rx % _SECP_N
    if r == 0:
        raise RuntimeError("Invalid ECDSA r=0")
    s = (pow(k, -1, _SECP_N) * (z + r * priv_int)) % _SECP_N
    if s == 0:
        raise RuntimeError("Invalid ECDSA s=0")
    rec_id = (ry & 1) | (2 if rx >= _SECP_N else 0)
    if s > _SECP_N // 2:
        s = _SECP_N - s
        rec_id ^= 1
    v = 27 + rec_id
    return "0x" + r.to_bytes(32, "big").hex() + s.to_bytes(32, "big").hex() + bytes([v]).hex()


# ---------------------------------------------------------------------------
# Strict DawnGlass SIWE (EIP-4361) Validator
# ---------------------------------------------------------------------------

def _parse_iso_utc(raw: str, field_name: str) -> datetime.datetime:
    s = raw.strip()
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.datetime.fromisoformat(s)
    except ValueError as exc:
        raise SIWEValidationError(f"Invalid ISO-8601 timestamp for {field_name}: {raw!r}") from exc
    if dt.tzinfo is None:
        raise SIWEValidationError(f"Timestamp for {field_name} missing timezone: {raw!r}")
    return dt.astimezone(datetime.timezone.utc)


def validate_dawnglass_siwe(
    canonical_message: str,
    expected_address: str,
    expected_nonce: Optional[str] = None,
    expected_domain: str = EXPECTED_DOMAIN,
    expected_uri: str = EXPECTED_URI,
    expected_chain_id: int = EXPECTED_CHAIN_ID,
    now_utc: Optional[datetime.datetime] = None,
) -> ParsedSIWE:
    """Strictly verify canonical SIWE message before signing.

    Refuses anything outside dawnglass.online auth on Ink Mainnet (57073).
    """
    if not isinstance(canonical_message, str) or not canonical_message.strip():
        raise SIWEValidationError("Empty SIWE message")
    if "\r" in canonical_message:
        raise SIWEValidationError("Refusing SIWE message with CR characters")

    lines = canonical_message.split("\n")
    # Expected canonical EIP-4361 structure:
    # 0: "<domain> wants you to sign in with your Ethereum account:"
    # 1: "<checksummed address>"
    # 2: ""
    # 3: "<single-line auth statement>"
    # 4: ""
    # 5+: Key: Value fields (URI, Version, Chain ID, Nonce, Issued At, Expiration Time)
    if len(lines) < 11:
        raise SIWEValidationError(f"SIWE message too short ({len(lines)} lines)")

    expected_header = f"{expected_domain} wants you to sign in with your Ethereum account:"
    if lines[0] != expected_header:
        raise SIWEValidationError(f"Unexpected SIWE domain header: {lines[0]!r}")

    msg_addr = lines[1].strip()
    expected_checksum = to_checksum_address(expected_address)
    if msg_addr.lower() != expected_checksum.lower():
        raise SIWEValidationError(f"SIWE address {msg_addr!r} does not match expected wallet {expected_checksum!r}")

    if lines[2] != "" or lines[4] != "":
        raise SIWEValidationError("Malformed SIWE blank separator lines")

    statement = lines[3]
    for pat in FORBIDDEN_STATEMENT_PATTERNS:
        if pat.search(statement):
            raise SIWEValidationError(f"Refusing SIWE statement containing forbidden keyword: {statement!r}")
    if not ALLOWED_STATEMENT_RE.match(statement):
        raise SIWEValidationError(f"Refusing unrecognized SIWE statement (must be Dawnglass auth only): {statement!r}")

    fields: dict[str, str] = {}
    allowed_fields = {"URI", "Version", "Chain ID", "Nonce", "Issued At", "Expiration Time"}
    for line in lines[5:]:
        if ": " not in line:
            raise SIWEValidationError(f"Malformed SIWE field line: {line!r}")
        k, v = line.split(": ", 1)
        if k not in allowed_fields:
            raise SIWEValidationError(f"Refusing unexpected SIWE field: {k!r}")
        if k in fields:
            raise SIWEValidationError(f"Duplicate SIWE field: {k!r}")
        fields[k] = v

    missing = allowed_fields - set(fields.keys())
    if missing:
        raise SIWEValidationError(f"Missing required SIWE fields: {sorted(missing)}")

    if fields["URI"] != expected_uri:
        raise SIWEValidationError(f"SIWE URI mismatch: {fields['URI']!r} != {expected_uri!r}")
    if fields["Version"] != "1":
        raise SIWEValidationError(f"Unsupported SIWE Version: {fields['Version']!r}")
    try:
        chain_id = int(fields["Chain ID"])
    except ValueError as exc:
        raise SIWEValidationError(f"Non-integer SIWE Chain ID: {fields['Chain ID']!r}") from exc
    if chain_id != expected_chain_id:
        raise SIWEValidationError(f"SIWE Chain ID mismatch: {chain_id} != {expected_chain_id}")

    nonce = fields["Nonce"]
    if not re.fullmatch(r"[A-Za-z0-9_-]{16,128}", nonce):
        raise SIWEValidationError(f"Suspicious SIWE nonce format: {nonce!r}")
    if expected_nonce is not None and nonce != expected_nonce:
        raise SIWEValidationError("SIWE Nonce does not match challengeId")

    now = now_utc or datetime.datetime.now(datetime.timezone.utc)
    issued_at = _parse_iso_utc(fields["Issued At"], "Issued At")
    expiration_time = _parse_iso_utc(fields["Expiration Time"], "Expiration Time")

    if expiration_time <= issued_at:
        raise SIWEValidationError("SIWE Expiration Time is not after Issued At")
    if (expiration_time - issued_at).total_seconds() > 3600:
        raise SIWEValidationError("Refusing SIWE message with abnormally long validity (>1h)")
    if expiration_time <= now:
        raise SIWEValidationError("SIWE message is already expired")
    if issued_at > now + datetime.timedelta(minutes=5):
        raise SIWEValidationError("SIWE Issued At is too far in the future")

    return ParsedSIWE(
        domain=expected_domain,
        address=msg_addr,
        statement=statement,
        uri=fields["URI"],
        version=fields["Version"],
        chain_id=chain_id,
        nonce=nonce,
        issued_at=issued_at,
        expiration_time=expiration_time,
    )


# ---------------------------------------------------------------------------
# Secure 0600 Key & Session File Helpers
# ---------------------------------------------------------------------------

def _assert_secure_file_mode(path: Path) -> None:
    st = os.stat(path)
    mode = stat.S_IMODE(st.st_mode)
    if mode & 0o077:
        raise PermissionError(
            f"Refusing to read {path} with insecure permissions {oct(mode)}; expected 0o600"
        )


def load_private_key_secure(key_path: Path) -> str:
    """Load private key hex from a 0600 file. Never returns/logs key outside signer scope."""
    if not key_path.exists():
        raise FileNotFoundError(f"Wallet key file missing: {key_path}")
    _assert_secure_file_mode(key_path)
    key = key_path.read_text(encoding="utf-8").strip()
    _normalize_private_key_bytes(key)  # Validate format without exposing content
    return key


def write_json_0600(path: Path, payload: dict[str, Any]) -> None:
    """Atomically write JSON file with strict 0600 permissions."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(json.dumps(payload, indent=2, ensure_ascii=False) + "\n")
    except Exception:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    os.chmod(tmp, 0o600)
    os.replace(tmp, path)
    os.chmod(path, 0o600)


def load_session_token(session_path: Path) -> Optional[dict[str, Any]]:
    """Load saved session JSON if present and 0600."""
    if not session_path.exists():
        return None
    _assert_secure_file_mode(session_path)
    try:
        data = json.loads(session_path.read_text(encoding="utf-8"))
        if isinstance(data, dict) and data.get("accessToken"):
            return data
    except Exception:
        return None
    return None


def save_session_token(
    session_path: Path,
    access_token: str,
    wallet_address: str,
    chain_id: int = EXPECTED_CHAIN_ID,
    auth_method: str = "wallet_siwe",
) -> None:
    """Persist accessToken to a 0600 secrets file (never logged)."""
    payload = {
        "site": EXPECTED_URI,
        "auth_method": auth_method,
        "wallet_address": to_checksum_address(wallet_address),
        "chain_id": chain_id,
        "accessToken": access_token,
        "obtained_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    write_json_0600(session_path, payload)


# ---------------------------------------------------------------------------
# HTTP SIWE Authenticator
# ---------------------------------------------------------------------------

@dataclass
class WalletAuthResult:
    status: str  # "authenticated" | "unlinked"
    wallet_address: str
    chain_id: int
    access_token: Optional[str] = None
    unlinked: bool = False
    canonical_message: str = ""
    challenge_id: str = ""


class WalletSIWEAuthenticator:
    """Performs DawnGlass HTTP SIWE login (`POST /v1/auth/challenges` -> verify)."""

    def __init__(
        self,
        key_path: Path,
        base_url: str = EXPECTED_URI,
        expected_address: Optional[str] = None,
        progress_header: str = DEFAULT_PROGRESS_HEADER,
        http_post_fn: Optional[Callable[[str, dict[str, Any]], dict[str, Any]]] = None,
        http_get_fn: Optional[Callable[[str, Optional[str]], dict[str, Any]]] = None,
    ):
        self.key_path = key_path
        self.base_url = base_url.rstrip("/")
        self.expected_address = to_checksum_address(expected_address) if expected_address else None
        self.progress_header = progress_header
        self._http_post = http_post_fn or self._default_http_post
        self._http_get = http_get_fn or self._default_http_get

    def _headers(self, access_token: Optional[str] = None, has_body: bool = False) -> dict[str, str]:
        h = {
            "User-Agent": USER_AGENT,
            "Accept": "application/json",
            "Origin": self.base_url,
            "Referer": f"{self.base_url}/",
            "X-Dawnglass-Progress": self.progress_header,
        }
        if has_body:
            h["Content-Type"] = "application/json"
        if access_token:
            h["Authorization"] = f"Bearer {access_token}"
        return h

    def _default_http_post(self, path: str, body: dict[str, Any]) -> dict[str, Any]:
        req = urllib.request.Request(
            url=f"{self.base_url}{path}",
            data=json.dumps(body).encode("utf-8"),
            headers=self._headers(has_body=True),
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                raw = resp.read().decode("utf-8")
                parsed = json.loads(raw) if raw else {}
                return parsed.get("data", parsed) if isinstance(parsed, dict) else parsed
        except urllib.error.HTTPError as e:
            err_body = e.read().decode("utf-8", errors="ignore")[:300]
            raise RuntimeError(f"HTTP {e.code} on POST {path}: {err_body}") from e

    def _default_http_get(self, path: str, access_token: Optional[str] = None) -> dict[str, Any]:
        req = urllib.request.Request(
            url=f"{self.base_url}{path}",
            headers=self._headers(access_token=access_token, has_body=False),
            method="GET",
        )
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                raw = resp.read().decode("utf-8")
                parsed = json.loads(raw) if raw else {}
                return parsed.get("data", parsed) if isinstance(parsed, dict) else parsed
        except urllib.error.HTTPError as e:
            err_body = e.read().decode("utf-8", errors="ignore")[:300]
            raise RuntimeError(f"HTTP {e.code} on GET {path}: {err_body}") from e

    def get_ink_config(self) -> dict[str, Any]:
        return self._http_get("/v1/auth/ink", None)

    def check_session_methods(self, access_token: str) -> dict[str, Any]:
        """Read-only authenticated check (`GET /v1/auth/methods`)."""
        return self._http_get("/v1/auth/methods", access_token)

    def authenticate(self, purpose: str = "login", now_utc: Optional[datetime.datetime] = None) -> WalletAuthResult:
        """Run strict off-chain SIWE challenge -> validate -> sign -> verify flow.

        Only `purpose='login'` is executed without Turnstile; if server responds
        `{"unlinked": true}`, returns status='unlinked' (NEVER attempts Turnstile bypass).
        """
        if purpose != "login":
            raise ValueError("Automated wallet auth only supports purpose='login' (register requires human Turnstile)")

        ink_cfg = self.get_ink_config()
        if not ink_cfg.get("enabled"):
            raise RuntimeError("DawnGlass Ink wallet authentication is disabled on server")
        chain_id = int(ink_cfg.get("chainId", 0))
        if chain_id != EXPECTED_CHAIN_ID:
            raise SIWEValidationError(f"Unexpected server Ink chainId={chain_id}; expected {EXPECTED_CHAIN_ID}")

        priv_key = load_private_key_secure(self.key_path)
        address = derive_address(priv_key)
        if self.expected_address and address.lower() != self.expected_address.lower():
            raise SIWEValidationError(
                f"Key at {self.key_path} derives {address}, expected {self.expected_address}"
            )

        challenge = self._http_post(
            "/v1/auth/challenges",
            {"address": address, "chainId": chain_id, "purpose": "login"},
        )
        challenge_id = str(challenge.get("challengeId", ""))
        canonical_msg = str(challenge.get("canonicalMessage", ""))
        if not challenge_id or not canonical_msg:
            raise SIWEValidationError("Server challenge response missing challengeId or canonicalMessage")

        # STRICT validation before touching signer
        validate_dawnglass_siwe(
            canonical_message=canonical_msg,
            expected_address=address,
            expected_nonce=challenge_id,
            expected_domain=EXPECTED_DOMAIN,
            expected_uri=self.base_url,
            expected_chain_id=chain_id,
            now_utc=now_utc,
        )

        # Off-chain EIP-191 signature (never logged/printed)
        signature = sign_eip191_message(priv_key, canonical_msg)
        del priv_key

        verify = self._http_post(
            "/v1/auth/verifications",
            {"challengeId": challenge_id, "signature": signature},
        )
        del signature

        token = verify.get("accessToken")
        if token:
            return WalletAuthResult(
                status="authenticated",
                wallet_address=address,
                chain_id=chain_id,
                access_token=str(token),
                unlinked=False,
                canonical_message=canonical_msg,
                challenge_id=challenge_id,
            )
        if verify.get("unlinked"):
            return WalletAuthResult(
                status="unlinked",
                wallet_address=address,
                chain_id=chain_id,
                access_token=None,
                unlinked=True,
                canonical_message=canonical_msg,
                challenge_id=challenge_id,
            )
        raise RuntimeError("Verification response returned neither accessToken nor unlinked=true")
