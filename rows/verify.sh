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
g++ -std=c++17 -march=native -O3 "$root/cuts.cpp" -o cuts
./enumerate
./cuts > cuts.txt
cmp cuts.txt "$root/cuts.txt"
python3 "$root/check.py"
cd "$root/../fusion/formal"
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
   lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp"/*.lean)
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Charge Bounds Move Exact; do
    lean -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo 'PASS all checks'
