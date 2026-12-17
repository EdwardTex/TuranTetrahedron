#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B replay.py
if (( $# )); then
    data=$(realpath "$1")
else
    data=$tmp
    g++ -std=c++17 -O3 ../../compensation/enumerate.cpp -o "$tmp/enum"
    (cd "$tmp"; ./enum > enum.log 2>&1)
fi
python3 -B catalogue.py "$data"
cp *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=$PWD
lean --version
for name in Scheme Expand Weights; do
    lean -o "$name.olean" -c "$name.c" "$name.lean" | tee "$name.log"
    leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$name.so" "$name.c"
done
lean --plugin=./Scheme.so --plugin=./Expand.so --plugin=./Weights.so Proof.lean | tee Proof.log
if grep -E 'sorryAx|warning:|error:' *.log; then exit 1; fi
echo 'PASS: 152 digraphs, 1043 schemes, 306834 tables, 5 reach weight comparisons, 0 survive'
cd - >/dev/null
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Transfer.lean")
fi
export LEAN_PATH="$(LEAN_PATH= lake env printenv LEAN_PATH)"
lean -j6 -R "$tmp" "$tmp/Transfer.lean" | tee "$tmp/Transfer.log"
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/Transfer.log"; then exit 1; fi
echo PASS
