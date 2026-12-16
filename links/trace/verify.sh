#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
if (( $# )); then
    data=$(realpath "$1")
else
    data=$tmp
    g++ -O3 -std=c++17 -march=native ../../compensation/enumerate.cpp -o "$tmp/enum"
    (cd "$tmp"; ./enum)
fi
python3 -B replay.py "$data"
cp *.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$tmp/Energy.lean")
fi
lake env lean --version
export LEAN_PATH=$(lake env printenv LEAN_PATH)
for name in Local Energy; do
    lean -j6 -R "$tmp" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo PASS
