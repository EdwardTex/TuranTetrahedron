#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$build"' EXIT
cp ../arithmetic/{Rank.lean,weights.py,verify.cpp} Cells.lean Edit.lean Link.lean Check.lean audit.cpp audit.py "$build/"
cd "$build"
unset PYTHONOPTIMIZE
export LEAN_PATH="$PWD" OMP_NUM_THREADS=${OMP_NUM_THREADS:-16}
lean --version
python3 audit.py > cells
g++ -std=c++17 -Wall -Wextra -O3 -march=native -fopenmp verify.cpp -o points
./points < point-cases
g++ -std=c++17 -Wall -Wextra -O3 -march=native -fopenmp audit.cpp -o audit
./audit < cells
{
  lean Edit.lean
  for x in Rank Cells Link; do
    lean -o "$x.olean" -c "$x.c" "$x.lean"
    leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o "$x.so" "$x.c"
  done
  lean -j"${LEAN_THREADS:-32}" --plugin=./Rank.so --plugin=./Cells.so --plugin=./Link.so Check.lean
} | tee proof.log
if grep -E 'sorryAx|warning:|error:' proof.log; then exit 1; fi
echo PASS
