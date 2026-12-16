#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean orientations.txt "$tmp/"
cd "$tmp"
g++ -std=c++17 -O3 -march=native "$root/enumerate.cpp" -o enumerate
g++ -std=c++17 -O3 -march=native "$root/find.cpp" -o find-rows
time ./enumerate
time ./find-rows > rebuilt.txt
cmp orientations.txt rebuilt.txt
time python3 "$root/verify.py"
time python3 "$root/lift.py"
time python3 "$root/test_raw.py"
time python3 "$root/pivot.py"
time python3 "$root/levels.py"
cd "$root/../fusion/formal"
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp"/*.lean)
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Budget Reverse Anchors Raw Pivot Pair Witness Edit Levels Six Wave Marginal Split Lift Integer; do
   time lean -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
   if grep -E 'warning:|sorryAx|error:|native_decide|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo 'PASS all checks'
