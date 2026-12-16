#!/usr/bin/env bash
set -euo pipefail
if (( $# )); then data=$(realpath "$1"); fi
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
if (( $# == 0 )); then
    data=$tmp
    (cd "$tmp"; g++ -std=c++17 -O3 -march=native "$root/../../compensation/enumerate.cpp" -o enumerate; ./enumerate)
fi
python3 -B search.py "$data" >"$tmp/found.txt"
cmp "$tmp/found.txt" attained.txt
python3 -B check.py "$data" "$tmp/Check.lean"
cp Catalogue.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
lean --version
lean -o Catalogue.olean -c Catalogue.c Catalogue.lean
leanc -O3 -fPIC -DLEAN_EXPORTING -shared -o Catalogue.so Catalogue.c
lean --plugin=./Catalogue.so Check.lean | tee result.log
if grep -E 'sorryAx|error:|warning:' result.log; then exit 1; fi
echo PASS
