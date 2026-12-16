#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == --cache ]];then
    mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
    lake exe cache get "${modules[@]}"
fi
if [[ -z "${LEAN_PATH:-}" ]];then
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
export LEAN_PATH="$d:$(python3 -c 'from pathlib import Path;import sys;print(":".join(str(Path(x).resolve())for x in sys.argv[1].split(":")))' "$LEAN_PATH")"
cp *.lean "$d/"
cd "$d"
date -u
lean --version
function check_module {
  echo "Compiling $1"
  time lean -o "$1.olean" "$1.lean" >"$1.txt" 2>&1 || { cat "$1.txt"; exit 1; }
  cat "$1.txt"
  if grep -Eq "sorryAx|error:|warning:|admit|failed" "$1.txt"; then exit 1; fi
}
for module in Data Rows Gram Sums Mix Proof Result Path Scale Escape Cone Consequence Masks Extension Repair Sample Layers Coupling; do
    check_module "$module"
done
grep -Fq "'Braid.Extension.shrink' depends on axioms:" Extension.txt
grep -Fq "'Braid.Extension.boundaryBound' depends on axioms:" Extension.txt
grep -Fq "'Braid.Layers.pairSums' depends on axioms:" Coupling.txt
echo PASS
date -u
