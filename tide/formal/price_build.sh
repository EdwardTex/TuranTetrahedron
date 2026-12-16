#!/usr/bin/env bash
# Usage: from a project with Mathlib installed, run
#   bash price_build.sh <verifier with slacks.tsv and data/> <scratch>
# Supply an *absolute* LEAN_PATH to reuse a separate Lake project if desired.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
ver=$(cd "${1:?verifier directory}" && pwd)
mkdir -p "${2:?scratch directory}"
dest=$(cd "$2" && pwd)
if [[ "$src" == "$dest" ]]; then echo 'Choose a separate scratch directory' >&2; exit 1; fi
if [[ -z "${LEAN_PATH:-}" ]]; then
  LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
LEAN_PATH=$(python3 -c 'from pathlib import Path;import sys;print(":".join(str(Path(a).resolve()) for a in sys.argv[1].split(":")))' "$LEAN_PATH")
export LEAN_PATH="$dest:$LEAN_PATH"
for f in Load Data Packed RawPrice Prices Masks Aux Bridge Coverage; do
  cp "$src/$f.lean" "$dest/"
done
cd "$dest"
if [[ ! -f Transfer.olean ]]; then
  cp "$src/Transfer.lean" .
  time lean -o Transfer.olean Transfer.lean
fi
function compile_price_module {
  time lean -o "$1.olean" "$1.lean"
}
function verify_table {
  python3 "$src/pack.py" "$ver/slacks.tsv"
  for f in Load Data Packed RawPrice Prices; do
    compile_price_module "$f" || return 1
  done
}
function verify_cover {
  cp "$src"/{makehint.sh,witness.py,witness.hpp} .
  bash makehint.sh "$ver"
  compile_price_module Masks
  compile_price_module Aux
  python3 "$src/runpart.py" 32
  seq 0 31 | xargs -P "${COVER_JOBS:-8}" -I% sh -c 'lean -o Run%.olean Run%.lean'
  python3 "$src/join.py"
  for f in Checked Bridge Coverage; do
    compile_price_module "$f"
  done
}
verify_table &
pid=$!
verify_cover
wait "$pid"
