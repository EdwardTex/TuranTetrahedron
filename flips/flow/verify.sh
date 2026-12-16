#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if (( $# )); then
    data=$(realpath "$1")
else
    data=$tmp
    g++ -O3 -std=c++17 -march=native ../../compensation/enumerate.cpp -o "$tmp/enum"
    (cd "$tmp"; ./enum)
fi
for name in audit small; do
    g++ -O3 -std=c++17 -Wall -Wextra "$name.cpp" -o "$tmp/$name"
done
"$tmp/small" "$data"
"$tmp/audit"
cp *.lean ../Nine.lean ../width/Batch.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Data.Real.Basic
fi
lake env lean --version
export PATH=$(lake env printenv PATH)
export LEAN_PATH=$(lake env printenv LEAN_PATH)
for name in Surplus Batch; do
    lean -j6 -R "$tmp" "$tmp/$name.lean" | tee "$tmp/$name.log"
done
cd "$tmp"
export LEAN_PATH=.
lean -o Nine.olean Nine.lean | tee Nine.log
lean NineFlow.lean | tee NineFlow.log
lean -o Sweep.olean -c Sweep.c Sweep.lean | tee Sweep.log
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o Sweep.so Sweep.c
lean -j16 --plugin=./Sweep.so Proof.lean | tee Proof.log
if grep -E 'warning:|sorryAx|error:' ./*.log; then exit 1; fi
echo PASS
