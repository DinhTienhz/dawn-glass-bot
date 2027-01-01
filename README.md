# DawnGlass Automation Bot

A Python bot for the browser/MMO game **DawnGlass** with a focus on safe, human-like
gameplay automation: questing, gathering, crafting, market trading, risk-aware combat,
dungeon preparation, and optional Gold Exchange listing helpers.

> **Disclaimer**: Use this software at your own risk. Automating a game may violate its
> Terms of Service and can lead to account restrictions. Always review the game's rules,
> use a dedicated/burner wallet, and keep private keys out of source control.

## Features

- Session scheduler with configurable active/rest hours and randomized human-like pauses
- Quest planning and turn-in, gathering, resource routing, and crafting arbitrage
- Risk-aware combat planner (group size, effective HP, resistances, blacklists)
- Dungeon preparation and key/bank handling
- Market sync, listing/relisting rules, stale-lot cleanup and sales history
- SIWE wallet authentication (off-chain only; no transactions are signed by the bot)
- Session/error persistence and safe recovery
- Offline test suite (no live credentials needed)

## Repository layout

```
bot/
  bot.py                     Main orchestration loop
  client.py                  HTTP/WebSocket API client
  colyseus.py                Colyseus realtime transport
  strategy.py                Quest/combat/dungeon decision logic
  market.py                  Market analysis and pricing rules
  crafting.py                Crafting arbitrage helpers
  dungeon.py                 Dungeon data helpers
  alt_pipeline.py            Alternate-character rotation policy
  wallet_auth.py             Off-chain SIWE authentication helpers
  wallet_register_browser.py Wallet registration browser bootstrap
  humanize.py                Human-like delays and micro-actions
  logger.py                  Structured event logger
  config.py                  Configuration dataclasses (env-configurable paths)
  run_bot.sh                 Convenience launcher
  tests/test_bot.py          Offline unit tests
  data/                      Static extracted game data (no credentials)
dashboard/
  board_view.py              "DawnGlass — LIVE STATUS" dashboard view (read-only)
  app.py                     Minimal local HTTP server for /board
```

## Requirements

- Python 3.11+
- `websockets` (for the realtime transport)
- Optional: `eth-account` — if not installed, `wallet_auth.py` falls back to its
  pure-Python secp256k1/Keccak implementation

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt
```

## Configuration

No credentials are included in this repository. Provide your own files with `0600`
permissions outside the repo (default location `~/.config/dawnglass/`):

- `account.json` — game account credentials/registration metadata
- `session.json` — saved access token (created by the login flow)
- `wallet.key` — private key for the wallet used for SIWE login (keep secret!)

Paths can be overridden with environment variables:

| Variable | Purpose |
|---|---|
| `DAWNGLASS_CONFIG_DIR` | Directory containing `account.json`, `session.json`, `wallet.key` |
| `DAWNGLASS_ACCOUNT_PATH` | Override `account.json` path |
| `DAWNGLASS_SESSION_PATH` | Override `session.json` path |
| `DAWNGLASS_WALLET_KEY_PATH` | Override `wallet.key` path |
| `DAWNGLASS_EXPECTED_WALLET_ADDRESS` | Expected login wallet address |
| `DAWNGLASS_STATE_DIR` / `DAWNGLASS_LOGS_DIR` | Runtime state/log directories |
| `DAWNGLASS_BOT_ROOT` | Bot runtime root (used by config and dashboard) |
| `DAWNGLASS_LOGS_FILE` | Override event log path read by the dashboard |
| `DAWNGLASS_GOLD_EXCHANGE_STATE` | Optional Gold Exchange state JSON for the dashboard panel |
| `DAWNGLASS_DASHBOARD_HOST` / `DAWNGLASS_DASHBOARD_PORT` | Dashboard bind address (default `127.0.0.1:8899`) |
| `DAWNGLASS_ACTIVE_START` / `DAWNGLASS_ACTIVE_END` | Active window `HH:MM` (default `07:10`–`02:10`) |
| `DAWNGLASS_PYTHON` | Python interpreter used by `run_bot.sh` |

## Dashboard ("DawnGlass — LIVE STATUS")

A read-only dashboard view of the bot state, logs, market, craft and optional Gold
Exchange state is included under `dashboard/`. It never reads credentials and redacts
wallet addresses/emails/tokens before rendering.

```bash
# Serve locally at http://127.0.0.1:8899/board
python3 dashboard/app.py

# Custom port and bot root
DAWNGLASS_DASHBOARD_PORT=9000 DAWNGLASS_BOT_ROOT=/path/to/bot python3 dashboard/app.py
```

Endpoints: `/board`, `/api/board`, `/api/board/logs`, `/healthz`. The server is
read-only and binds to localhost by default; do not expose it publicly without
your own authentication/reverse-proxy setup. Systemd service/timer status is shown
when `systemctl --user` is available, otherwise the UI degrades gracefully.

## Running

```bash
# From the repository root
python3 -m bot.bot --help
./bot/run_bot.sh --day-loop
```

Use `--once` for a single cycle, or `--day-loop` for a continuous scheduled loop.

## Tests

```bash
python3 -m unittest discover -s bot/tests
```

The tests use temporary directories and inline test fixtures; they do not require
network access, game credentials, or a wallet key.

## Security notes

- Never commit `account.json`, `session.json`, `wallet.key`, `.env`, browser profiles,
  state, logs, or backups. `.gitignore` blocks these by default.
- `wallet_auth.py` signs only canonical DawnGlass SIWE login messages; it does not
  send on-chain transactions or approvals.
- Prefer a burner wallet and a dedicated browser profile for any automation.
- Review the game's Terms of Service before using automation.

## License

No license is granted unless explicitly added by the repository owner.
