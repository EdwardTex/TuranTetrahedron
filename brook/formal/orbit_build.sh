#!/usr/bin/env bash
# Run in the Lake project. Argument 1 is the temporary build directory
# containing the outputs of price_build.sh and the decomposition proof.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
dest=$(cd "${1:?scratch directory}" && pwd)
if [[ "$src" == "$dest" ]]; then echo 'Choose a separate scratch directory' >&2; exit 1; fi
if [[ -z "${LEAN_PATH:-}" ]]; then
  LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
LEAN_PATH=$(python3 -c 'from pathlib import Path;import sys;print(":".join(str(Path(a).resolve()) for a in sys.argv[1].split(":")))' "$LEAN_PATH")
export LEAN_PATH="$dest:$LEAN_PATH"
# Compile the project's pinned Mathlib counting lemma in scratch when
# only the transitive cache for Transfer.lean is present.
cp "${MATHLIB_SOURCE:-.lake/packages/mathlib}/Mathlib/Data/Fintype/Perm.lean" "$dest/FintypePerm.lean"
cp "$src"/{OrbitFast,Orbit,PriceCheck,OrbitMatch}.lean "$dest/"
cd "$dest"
for file in CutCore PieceCore OrbitFast; do
  time lean -o "$file.olean" -c "$file.c" "$file.lean"
  leanc -DLEAN_EXPORTING -O3 -fPIC -shared -o "$file.so" "$file.c"
done
for file in FintypePerm Orbit PriceCheck OrbitMatch; do
  time lean -o "$file.olean" "$file.lean"
done
python3 "$src/batches.py"
# The plug-ins are compiled exclusively from the above Lean sources.
# Each job computes its own Gram matrices before checking its row interval.
time seq 0 111 | xargs -P "${ORBIT_JOBS:-4}" -I% sh -c '
   echo "Checking group % of 0..111"
   lean --plugin=./CutCore.so --plugin=./PieceCore.so --plugin=./OrbitFast.so \
      -o Sweep%.olean Sweep%.lean'
time lean -o Complete.olean Complete.lean
