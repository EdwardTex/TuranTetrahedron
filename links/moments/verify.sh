#!/usr/bin/env bash
set -euo pipefail
if (( $# )); then data=$(realpath "$1"); fi
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
unset PYTHONOPTIMIZE
python3 -B audit.py
cd ../../fusion/formal
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Ring/Finset.olean ]]; then
  lake exe cache get $(awk '$1=="import" {print $2}' "$root/Moments.lean")
fi
lake env lean --version
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for x in Line Moments Example; do
  lean "$root/$x.lean" | tee "$tmp/$x.log"
  if grep -Eq 'sorryAx|warning:|error:' "$tmp/$x.log"; then exit 1; fi
done
if (( $# == 0 )); then
  data=$tmp
  (cd "$tmp"; g++ -O3 -std=c++17 "$root/../../compensation/enumerate.cpp" -o enumerate; ./enumerate)
fi
cp "$root/Catalogue.lean" "$tmp/"
python3 "$root/catalogue.py" "$data" "$tmp/Check.lean"
cd "$tmp"
export LEAN_PATH="$tmp"
{
  lean -o Catalogue.olean -c Catalogue.c Catalogue.lean
  leanc -O3 -fPIC -DLEAN_EXPORTING -shared -o Catalogue.so Catalogue.c
  lean --plugin=./Catalogue.so Check.lean
} | tee catalogue.log
if grep -Eq 'sorryAx|warning:|error:' catalogue.log; then exit 1; fi
echo PASS
