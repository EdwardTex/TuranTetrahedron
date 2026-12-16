#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp Five.lean Shadow.lean ../Arrows.lean "$tmp/"
python3 -B verify.py "$tmp/Table.lean"
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Convex/Topology.olean ]]; then
  lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/"*.lean)
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Five Table Arrows Shadow; do
    lean -j6 -R "$tmp" "$tmp/$name.lean" -o "$tmp/$name.olean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
echo PASS
