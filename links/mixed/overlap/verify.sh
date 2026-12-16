#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
cp *.lean core.txt "$tmp/"
if (( $# )); then
    cp "$1"/*.dat "$tmp/"
else
    (cd "$tmp" && g++ -std=c++17 -O3 -march=native "$root/../../../compensation/enumerate.cpp" -o enumerate && ./enumerate)
fi
cd "$tmp"
python3 "$root/core.py"
python3 "$root/seven.py"
g++ -std=c++17 -O3 "$root/reject.cpp" -o reject
./reject <core.txt
lean --version
export LEAN_PATH="$tmp"
lean -o Core.olean Core.lean
lean Witness.lean | tee Witness.log
lean Price.lean | tee Price.log
cd "$root/../../../fusion/formal"
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Bound.lean")
fi
unset LEAN_PATH
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -R "$tmp" "$tmp/Bound.lean" | tee "$tmp/Bound.log"
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp"/*.log; then exit 1; fi
echo 'PASS'
