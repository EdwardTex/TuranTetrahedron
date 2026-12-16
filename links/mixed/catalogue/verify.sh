#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset PYTHONOPTIMIZE
cp Bipartite.lean "$tmp/"
cd "$tmp"
if (( $# == 0 )); then
    g++ -std=c++17 -O3 -march=native "$root/../../../compensation/enumerate.cpp" -o enumerate
    ./enumerate
else
    # Use a previously reconstructed catalogue directory.
    cp "$1"/*.dat .
fi
g++ -std=c++17 -O3 "$root/find.cpp" -o findWitness
./findWitness >out.txt
python3 -B "$root/check.py"
cmp bipartite.txt "$root/bipartite.txt"
python3 -B "$root/seven.py"
export LEAN_PATH="$tmp"
lean --version
lean -o Bipartite.olean Bipartite.lean
lean Witnesses.lean | tee kernel.log
if grep -E 'warning:|sorryAx|error:|Lean.ofReduceBool' kernel.log; then exit 1; fi
echo 'PASS all 218 Lean evaluations'
