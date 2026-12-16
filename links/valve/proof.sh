#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Group/Finset.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$root/Count.lean")
fi
lake env lean --version
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for name in Count Transfer Price Circles; do
    lean "$root/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
python3 -B "$root/examples.py"
echo PASS
