#!/usr/bin/env bash
# Called by TIDE_AUDIT=1 bash replay.sh after the two endpoint audits.
set -euo pipefail
ver=$(cd "$1" && pwd)
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
abs=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$(python3 -c 'from pathlib import Path;import sys;print(":".join(str(Path(a).resolve()) for a in sys.argv[1].split(":")))' "$abs")"
echo "Catalogue and price proof with ${COVER_JOBS:-8} jobs"
cp {Transfer,Extremal,Drift,Average,Moment,Score,Gram,Certificate,CutCore,PieceCore,DataTide,Piece,Packet,MatrixSound,Filter,GramSound,Concrete,Cut,Projections,PieceEq,Assembly}.lean "$tmp/"
cd "$tmp"
function compile_module {
  lean -o "$1.olean" "$1.lean"
}
lean --version
compile_module Transfer
bash "$src/price_build.sh" "$ver" "$tmp" &
prices=$!
python3 -B "$src/make_concrete.py" "$src/.."
for f in Extremal Drift Average Moment Score Gram Certificate CutCore PieceCore DataTide Piece Packet MatrixSound Filter GramSound Concrete; do compile_module "$f"; done
wait "$prices"
g++ -O3 -std=c++17 -fopenmp -march=native -ftrapv "$src/audit_concrete.cpp" -o audit_concrete
./audit_concrete
for f in Cut Projections PieceEq Assembly; do compile_module "$f"; done
echo "PASS: Lean reduction and external check of Matches."
if [[ "${TIDE_AUDIT:-1}" == 2 ]]; then
  export MATHLIB_SOURCE="$src/.lake/packages/mathlib"
  bash "$src/orbit_build.sh" "$tmp"
  cp "$src/Finish.lean" .
  compile_module Finish
  echo "PASS: Tide.tetrahedronDensity_le"
  for f in Centered FiniteGain Outer Cross Curve Degree StrongGain Strength; do
    cp "$src/$f.lean" .
    compile_module "$f"
  done
  echo "PASS: Tide.verifiedDegreeBound"
fi
