#!/usr/bin/env bash
# Run with `lake env bash .github/checks/check-namespace-ownership.sh` from the repository root.
set -euo pipefail

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
mkdir -p "$work/OwnershipFixtures"
for fixture in Dependency Foreign; do
  lean -R .github/checks -o "$work/OwnershipFixtures/$fixture.olean" ".github/checks/OwnershipFixtures/$fixture.lean"
done

audit=(lean --run .github/checks/NamespaceOwnership.lean)
"${audit[@]}" OwnershipFixtures.Dependency
status=0
"${audit[@]}" OwnershipFixtures.Foreign > "$work/report" 2>&1 || status=$?
cat "$work/report"
[[ $status == 1 ]]
for message in \
  'declares FFL.foreignDeclaration' \
  'declares Nat.foreignDeclaration' \
  'declares FirstOrder.foreignDeclaration' \
  'declares FFL.Fabricated.eq_1' \
  'declares FFL.FirstOrder.Semiterm.fn.extraLaw' \
  'exports FFL.localApi as an alias of Turing.OwnershipFixtures.localApi'; do
  grep -Fx "OwnershipFixtures.Foreign $message" "$work/report"
done > /dev/null
