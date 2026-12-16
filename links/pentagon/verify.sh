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
    g++ -std=c++17 -O3 -march=native ../../compensation/enumerate.cpp -o "$tmp/enum"
    (cd "$tmp"; ./enum > enum.log 2>&1)
fi
python3 -B replay.py
python3 -B catalogue.py "$data" "$tmp"
cmp examples.txt "$tmp/examples.txt"
cp *.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/FieldSimp.olean ]]; then
    lake exe cache get $(awk '$1=="import" {print $2}' "$tmp/Balance.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Balance Patterns Escape Catalogue Witness; do
    lean -j8 -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo PASS
