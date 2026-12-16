#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean *.txt "$tmp/"
python3 -B verify.py
python3 -B patterns.py
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Real/Sqrt.olean ]]; then
  lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$tmp/Count.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
for name in Count Slots; do
    lean -j6 -R "$tmp" "$tmp/$name.lean" | tee "$tmp/$name.log"
    if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/$name.log"; then exit 1; fi
done
cd "$tmp"
lean Six.lean -c six.c
leanc -O3 -o six six.c
./six
echo PASS
