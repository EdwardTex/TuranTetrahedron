#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
cp *.lean "$tmp/"
cd "$tmp"
g++ -std=c++17 -march=native -O3 "$root/../compensation/enumerate.cpp" -o enumerate
./enumerate
python3 "$root/inspect_links.py"
cmp roots.txt "$root/roots.txt"
python3 -B "$root/seven.py" > seven.txt
cmp seven.txt "$root/seven.txt"
cat seven.txt
python3 -B "$root/trades.py" > trades.txt
cmp trades.txt "$root/trades.txt"
cat trades.txt
python3 -B "$root/joint.py"
python3 -B "$root/chord.py" > chord.txt
cmp chord.txt "$root/chord.txt"
cat chord.txt
cd "$root/../fusion/formal"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/Hall/Finite.olean || ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
   lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp"/*.lean)
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Counts Degree Seven Arrows Cycles Matching Joint; do
    lean -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
(cd "$tmp" && python3 -B "$root/unrooted.py")
echo 'PASS all checks'
