#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
    echo "Usage: bash scripts/check.sh [--full]" >&2
    exit 2
fi

python3 scripts/source.py --check
if [[ $# -eq 1 ]]; then
    # Building the audit's imports also builds Solution and every audited proof.
    targets=(+Challenge)
    while IFS= read -r module; do
        targets+=("+$module")
    done < <(awk '/^(public )?import (all )?[A-Za-z0-9_.]+$/ { print $NF }' Audit.lean)
    lake build "${targets[@]}"
    lean_path=$(lake env printenv LEAN_PATH)
    LEAN_PATH="$lean_path" lean -j1 -M1536 Audit.lean | python3 scripts/check_audit.py
fi
