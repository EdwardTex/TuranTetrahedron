#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$build"' EXIT
cp Cuts.lean Bounds.lean Swap.lean Proof.lean audit.py "$build/"
cd "$build"
unset PYTHONOPTIMIZE
python3 audit.py
export LEAN_PATH="$PWD"
lean --version
{
  lean Swap.lean
  for p in Cuts Bounds; do
    lean -o "$p.olean" -c "$p.c" "$p.lean"
    leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$p.so" "$p.c"
  done
  lean --plugin=./Cuts.so --plugin=./Bounds.so Proof.lean
} | tee proof.log
if grep -E 'sorryAx|warning:|error:' proof.log; then exit 1; fi
echo PASS
