#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
  echo "Usage: bash Turing/export.sh {--library|--bridge|MACHINE} NEW_DIRECTORY" >&2
  exit 2
fi

machine="$1"
repo="$(cd "$(dirname "$0")/.." && pwd)"
destination="$2"
if [[ $machine != --library && $machine != --bridge && ( $machine == */* || ! -f "$repo/$machine/formalization/lakefile.toml" ) ]]; then
  echo "No machine formalization found for $machine" >&2
  exit 2
fi
if [[ -e $destination || -L $destination ]]; then
  echo "Export destination already exists: $destination" >&2
  exit 2
fi

# Export the complete Lake packages, including sources imported by other modules
# of Turing. Take the snapshot before creating the destination to avoid recursion.
sources=(LICENSE lakefile.toml lake-manifest.json lean-toolchain Turing Vendor
  .github/checks .github/benchmarks)
manifest="$repo/lake-manifest.json"
if [[ $machine == --bridge ]]; then
  manifest="$repo/Vendor/CryptidsPort/Bridge/lake-manifest.json"
elif [[ $machine != --library ]]; then
  sources+=("$machine/README.md" "$machine/formalization")
  manifest="$repo/$machine/formalization/lake-manifest.json"
  for directory in data docs licenses paper provenance scripts; do
    if [[ -d "$repo/$machine/$directory" ]]; then
      sources+=("$machine/$directory")
    fi
  done
fi
archive=$(python3 -c 'import tempfile; f = tempfile.NamedTemporaryFile(delete=False); print(f.name); f.close()')
trap 'rm -f -- "$archive"' EXIT
vendor_excludes=()
dependencies=$(python3 - "$manifest" <<'PYTHON'
import json
from pathlib import Path
import sys

manifest = json.loads(Path(sys.argv[1]).read_text())
# The selected package may itself be the optional bridge. A manifest lists
# dependencies separately from its own name.
print(manifest["name"])
for package in manifest["packages"]:
    print(package["name"])
PYTHON
)
if ! grep -Fxq Cryptids <<< "$dependencies"; then
  vendor_excludes+=(--exclude=Vendor/Cryptids --exclude=Vendor/CryptidsPort
    --exclude=.github/checks/CryptidsRegister.lean)
elif ! grep -Fxq TuringCryptids <<< "$dependencies"; then
  vendor_excludes+=(--exclude=Vendor/CryptidsPort/Bridge)
fi
COPYFILE_DISABLE=1 tar --no-xattrs -cf "$archive" -C "$repo" ${vendor_excludes[@]+"${vendor_excludes[@]}"} \
  --exclude=.git --exclude=.lake --exclude=__pycache__ --exclude=.DS_Store \
  --exclude='*.olean' --exclude='*.olean.*' --exclude='*.ilean' --exclude='*.trace' \
  --exclude='*.ir' --exclude='*.ir.*' \
  "${sources[@]}"
mkdir -- "$destination"
tar -xf "$archive" -C "$destination"
if grep -Fxq Cryptids <<< "$dependencies"; then
  python3 "$destination/Vendor/CryptidsPort/prepare.py"
fi
