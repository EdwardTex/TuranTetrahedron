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
python3 -B catalogue.py "$data"
python3 -B trade.py "$data"
python3 -B verify.py
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Linarith.olean ]]; then
  lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' "$root/Cover.lean")
fi
lake env lean --version
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"

lean -j6 -R "$root" "$root/Cover.lean" | tee "$tmp/Cover.log"
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' "$tmp/Cover.log"; then exit 1; fi
cd "$root"
lean Six.lean -c "$tmp/six.c"
leanc -O3 -o "$tmp/six" "$tmp/six.c"
"$tmp/six"
echo PASS
