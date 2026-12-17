#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B replay.py
lean Directions.lean | tee "$tmp/dir.log"
if grep -E "warning:|sorryAx|error:|Lean.ofReduceBool" "$tmp/dir.log"; then exit 1; fi
cp Chain.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Chain.lean")
fi
lake env lean --version
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j6 -R "$tmp" "$tmp/Chain.lean" | tee "$tmp/test.log"
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/test.log"; then exit 1; fi
echo PASS
