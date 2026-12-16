#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
cp *.lean "$tmp/"
cd "$tmp"
python3 "$root/generate.py"
cmp trees.txt "$root/trees.txt"
python3 "$root/example.py"
g++ -std=c++17 -march=native -O3 "$root/../compensation/enumerate.cpp" -o enumerate
g++ -std=c++17 -march=native -O3 "$root/cuts.cpp" -o cuts
./enumerate
./cuts > cuts.txt
cat cuts.txt
cmp cuts.txt "$root/cuts.txt"
cd "$root/../fusion/formal"
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
   lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp"/*.lean)
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Local Bounds Diagonal Fan; do
    lean -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:' "$tmp/$name.log"; then exit 1; fi
    if [[ "$name" != Fan ]] && grep -q 'Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo 'PASS all checks'
