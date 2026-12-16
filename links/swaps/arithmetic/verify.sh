#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$build"' EXIT
cp Rank.lean Check.lean weights.py verify.cpp "$build/"
cd "$build"
unset PYTHONOPTIMIZE
python3 weights.py > cases
g++ -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra verify.cpp -o verify
OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} ./verify < cases
export LEAN_PATH="$PWD"
lean --version
{
  lean -o Rank.olean -c Rank.c Rank.lean
  leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o Rank.so Rank.c
  lean -j"${LEAN_THREADS:-32}" --plugin=./Rank.so Check.lean
} | tee proof.log
if grep -E 'sorryAx|warning:|error:' proof.log; then exit 1; fi
echo PASS
