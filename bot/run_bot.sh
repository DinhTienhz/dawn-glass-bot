#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PYTHONPATH="${ROOT}:${PYTHONPATH:-}"

# Neutralize legacy hour-only 08:00-23:00 env vars inherited from a systemd unit
# when no explicit HH:MM or minute-level override is provided, so ScheduleConfig's
# canonical 07:10-02:10 VN active window (rest 02:10-07:10 VN) applies consistently.
if [[ -z "${DAWNGLASS_ACTIVE_START:-}" && -z "${DAWNGLASS_ACTIVE_END:-}" \
   && -z "${DAWNGLASS_ACTIVE_START_MINUTE:-}" && -z "${DAWNGLASS_ACTIVE_END_MINUTE:-}" \
   && "${DAWNGLASS_ACTIVE_START_HOUR:-}" == "8" && "${DAWNGLASS_ACTIVE_END_HOUR:-}" == "23" ]]; then
  unset DAWNGLASS_ACTIVE_START_HOUR
  unset DAWNGLASS_ACTIVE_END_HOUR
fi

PYTHON_BIN="${DAWNGLASS_PYTHON:-python3}"
exec "${PYTHON_BIN}" -m bot.bot "$@"
