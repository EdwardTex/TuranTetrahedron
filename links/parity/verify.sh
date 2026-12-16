#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if (( $# )); then
    data=$(realpath "$1")
else
    data="$tmp"
    (cd "$tmp"; g++ -O3 -std=c++17 -march=native "$root/../../compensation/enumerate.cpp" -o enumerate; ./enumerate)
fi
python3 -B verify.py
g++ -std=c++17 -O3 pack.cpp -o "$tmp/pack"
"$tmp/pack" "$data" > "$tmp/packing.txt"
python3 -B profile.py "$data" "$tmp/packing.txt"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
  lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$root/Measure.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Measure Law Collision; do
    lean -j6 -R "$root" "$root/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo PASS
