#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B audit.py
cp Square.lean "$tmp/"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
    lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Square.lean")
fi
lake env lean --version
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j6 -R "$tmp" "$tmp/Square.lean" | tee "$tmp/test.log"
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/test.log"; then exit 1; fi
echo PASS
