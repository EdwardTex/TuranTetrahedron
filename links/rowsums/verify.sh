#!/usr/bin/env bash
set -euo pipefail
data=""
if (( $# )); then data=$(realpath "$1"); fi
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ -z "$data" ]]; then
    data="$tmp"
    (cd "$tmp"; g++ -O3 -std=c++17 -march=native "$root/../../compensation/enumerate.cpp" -o enumerate; ./enumerate)
fi
python3 -B latin_check.py
python3 -B check.py "$data" "$tmp/Cases.lean"
cp *.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
  lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$root/Cost.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH | tr ":" "\n" | while read -r dir; do realpath -m "$dir"; done | paste -sd:)"
cd "$tmp"
lean -j6 -o Catalogue.olean Catalogue.lean
for name in Cases Diagonal Cost; do
    lean -j6 "$name.lean" | tee "$name.log"
    if grep -E 'warning:|sorryAx|error:' "$name.log"; then exit 1; fi
done
echo PASS
