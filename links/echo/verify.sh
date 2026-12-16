#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
if (( $# )); then
    data=$(realpath "$1")
else
    data=$tmp
    (cd "$tmp"; g++ -O3 -std=c++17 -march=native "$root/../../compensation/enumerate.cpp" -o enumerate; ./enumerate)
fi
cp *.lean "$tmp/"
python3 -B prices.py "$data" > "$tmp/witnesses.txt" 2> "$tmp/stats"
cmp witnesses.txt "$tmp/witnesses.txt"
cat "$tmp/stats"
python3 -B replay.py "$data" "$tmp/Cases.lean"
python3 -B star.py
(cd "$data"; sha256sum {3..13}.dat)
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$tmp/Algebra.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Algebra Local Catalogue Cases; do
    lean -j6 -R "$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo PASS
