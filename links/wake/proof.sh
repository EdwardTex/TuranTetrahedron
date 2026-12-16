#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B catalogue.py > "$tmp/rows"
cmp catalogue.txt "$tmp/rows"
tail -11 "$tmp/rows"
python3 -B verify.py
lean --version
lean Local.lean
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Group/Finset.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$root/Algebra.lean")
fi
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean "$root/Algebra.lean"
echo PASS
