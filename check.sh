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

# External consumers should be able to import the library without depending on
# a particular machine package or submission namespace.
python3 - <<'PY'
from pathlib import Path
import re

machine_name = re.compile(r"Palomar|(?:ZF|PA|I[03]|Berkeley|(?<![a-z0-9])B)[-_]?[0-9]{3,}", re.IGNORECASE)
for source in sorted(Path("Turing").rglob("*")):
    if machine_name.search(str(source)):
        raise SystemExit(f"Machine-specific library path: {source}")
    if source.suffix in {".lean", ".sh"}:
        for number, line in enumerate(source.read_text().splitlines(), start=1):
            match = machine_name.search(line)
            if match:
                raise SystemExit(f"{source}:{number}: machine-specific name {match.group()}")
PY

for script in "${scripts[@]}"; do
  bash -- "$script" "$@"
done
