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
  .github/ci .github/audit .github/tests .github/benchmarks)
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
stage=""
cleanup() {
  rm -f -- "$archive"
  if [[ -n $stage ]]; then
    rm -rf -- "$stage"
  fi
}
trap cleanup EXIT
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
    --exclude=.github/tests/Bridge)
elif ! grep -Fxq TuringCryptids <<< "$dependencies"; then
  vendor_excludes+=(--exclude=Vendor/CryptidsPort/Bridge)
fi
# The publication planner and its routing tests require the full machine inventory.
COPYFILE_DISABLE=1 tar --no-xattrs -cf "$archive" -C "$repo" ${vendor_excludes[@]+"${vendor_excludes[@]}"} \
  --exclude=.github/ci/publication.py --exclude=.github/ci/tests/test_ci.py --exclude=.github/ci/tests/test_distribution.py \
  --exclude=.git --exclude=.lake --exclude=__pycache__ --exclude=.DS_Store \
  --exclude='*.olean' --exclude='*.olean.*' --exclude='*.ilean' --exclude='*.trace' \
  --exclude='*.ir' --exclude='*.ir.*' \
  "${sources[@]}"
# Use a sibling stage so the destination appears in one rename after preparation.
destination="${destination%/}"
stage=$(mktemp -d -- "$(dirname -- "$destination")/.turing-export.XXXXXXXX")
tar -xf "$archive" -C "$stage"
if grep -Fxq Cryptids <<< "$dependencies"; then
  python3 "$stage/Vendor/CryptidsPort/prepare.py"
fi
if [[ $OSTYPE == darwin* ]]; then
  # BSD mv lacks the no-target-directory option. Never nest a staged export.
  python3 - "$stage" "$destination" <<'PYTHON'
import os, sys
source, target = sys.argv[1:]
if not os.path.lexists(target):
    os.rename(source, target)
PYTHON
else
  mv -T --no-clobber -- "$stage" "$destination"
fi
if [[ -d $stage ]]; then
  echo "Export destination appeared during preparation: $destination" >&2
  exit 2
fi
stage=""
