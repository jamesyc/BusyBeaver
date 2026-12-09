#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/check.sh [--full]" >&2
  exit 2
fi

python3 scripts/check.py

if [[ $# -eq 1 ]]; then
  cd formalization
  export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
  lake --fail-fast build +Solution +Challenge +I3_276.Machine.HaltGate
  lake env lean -j1 -M2048 Audit.lean
fi
