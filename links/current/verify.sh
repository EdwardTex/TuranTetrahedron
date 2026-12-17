#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
if (( $# )); then
    data=$(realpath "$1")
else
    data=$tmp
    g++ -std=c++17 -O3 -march=native ../../compensation/enumerate.cpp -o "$tmp/enum"
    (cd "$tmp"; ./enum > enum.log 2>&1)
fi
python3 -B replay.py "$data"
cp Flow.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Flow.lean")
fi
lake env lean --version
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j6 -R "$tmp" "$tmp/Flow.lean" | tee "$tmp/test.log"
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/test.log"; then exit 1; fi
echo PASS
