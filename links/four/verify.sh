#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$build"' EXIT
cp Four.lean Proof.lean audit.py check.cpp "$build/"
cd "$build"
python3 audit.py
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp check.cpp -o check
OMP_NUM_THREADS=${OMP_NUM_THREADS:-8} ./check < table.txt | LC_ALL=C sort
export LEAN_PATH="$PWD"
lean --version
lean -o Four.olean -c Four.c Four.lean
leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o Four.so Four.c
lean --plugin=./Four.so Proof.lean | tee proof.log
if grep -E 'sorryAx|warning:|error:' proof.log; then exit 1; fi
echo PASS
