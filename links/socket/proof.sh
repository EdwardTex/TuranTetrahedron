#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
unset PYTHONOPTIMIZE
python3 -B check.py
python3 -B core.py
lean --version
lean Core.lean
lean Model.lean
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Order/BigOperators/Group/Finset.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$root/Bounds.lean")
fi
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean "$root/Bounds.lean"
echo PASS
