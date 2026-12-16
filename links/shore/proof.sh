#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
unset PYTHONOPTIMIZE
python3 -B check.py
lean --version
lean Edit.lean
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Group/Finset.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$root/Energy.lean")
fi
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean "$root/Energy.lean"
echo PASS
