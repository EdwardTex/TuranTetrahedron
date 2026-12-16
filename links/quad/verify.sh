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
    g++ -std=c++17 -O3 -march=native ../../compensation/enumerate.cpp -o "$tmp/enum"
    (cd "$tmp"; ./enum > enum.log 2>&1)
fi
python3 -B catalogue.py "$data"
cp *.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp"/*.lean)
fi
lake env lean --version
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for name in Local Bounds; do
    lean -j6 -R "$tmp" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo PASS
