#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/check.sh [--full]" >&2
  exit 2
fi

export PYTHONDONTWRITEBYTECODE=1
python3 scripts/generate_challenge.py --check
python3 scripts/check_published_statement.py --check
python3 scripts/check_machine.py
python3 scripts/generate_source.py --check
python3 scripts/generate_decoder_ranges.py --check

if [[ $# -eq 1 ]]; then
  cd formalization
  export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
  lake --fail-fast build +Challenge +Solution
  lake env lean -j1 -M4096 -DElab.async=false Audit.lean
fi
