#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
cp *.lean ../Arrows.lean "$tmp/"
cd "$tmp"
if (( $# )); then
    cp "$1"/*.dat .
else
    g++ -std=c++17 -O3 -march=native "$root/../../compensation/enumerate.cpp" -o enumerate
    ./enumerate
fi
python3 -B "$root/catalogue.py"
cmp choices.txt "$root/choices.txt"
cd "$root/../../fusion/formal"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Arrows.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Arrows Cost Catalogue Trap Witness; do
    lean -j8 -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo 'PASS all link cover checks'
