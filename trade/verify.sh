#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean jumps.txt "$tmp/"
cd "$tmp"
unset PYTHONOPTIMIZE
for file in closure distance ../compensation/enumerate; do
    g++ -std=c++17 -O3 -march=native "$root/$file.cpp" -o "${file##*/}"
done
python3 "$root/eleven.py"
python3 "$root/words.py"
seq 0 7 | xargs -n1 -P4 ./closure | sort > closure.txt
cmp closure.txt "$root/closure.txt"
cat closure.txt
./enumerate
./distance > distances
cmp distances "$root/distances.txt"
python3 "$root/paths.py"
cmp trees.txt "$root/trees.txt"
cd "$root/../fusion/formal"
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
   lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp"/*.lean)
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Word Curve Eleven; do
    lean -R "$tmp" -o "$tmp/$name.olean" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|native_decide|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo 'PASS all checks'
