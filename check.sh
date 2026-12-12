#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

python3 -m unittest discover -s .github/ci
python3 -m unittest discover -s .github/audit
python3 .github/ci/check_library.py
python3 .github/ci/foundation_provenance.py --check

if [[ $# -gt 0 && $1 != --* ]]; then
  if [[ $1 == */* || ! -f "$1/scripts/check.sh" ]]; then
    echo "Unknown machine: $1" >&2
    exit 2
  fi
  scripts=("$1/scripts/check.sh")
  shift
else
  shopt -s nullglob
  scripts=(*/scripts/check.sh)
  if (( ${#scripts[@]} == 0 )); then
    echo "No machine check scripts found" >&2
    exit 1
  fi
fi

for script in "${scripts[@]}"; do
  bash -- "$script" "$@"
done
