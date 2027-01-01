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
| `DAWNGLASS_ACTIVE_START` / `DAWNGLASS_ACTIVE_END` | Active window `HH:MM` (default `07:10`–`02:10`) |
| `DAWNGLASS_PYTHON` | Python interpreter used by `run_bot.sh` |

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
