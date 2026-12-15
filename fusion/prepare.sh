#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
td="$(mktemp -d)"
trap 'rm -rf "$td"' EXIT
export RESULTDIR="$td"
base=base
[ -f "$base/offline.sh" ]
(cd "$base" && sha256sum -c --quiet SHA256SUMS)
cp -a "$base" "$td/fresh"
sed -i '/^if .*LEAN_REPLAY/i cp slacks.tsv "$RESULTDIR/"; dd if=data/k4_n7_tables.bin of="$RESULTDIR/masks.bin" bs=1M skip=7724 count=10364800 iflag=skip_bytes,count_bytes status=none' "$td/fresh/offline.sh"
export LEAN_REPLAY=1 OMP_NUM_THREADS="${OMP_NUM_THREADS:-56}"
bash "$td/fresh/offline.sh"
python3 catalog.py "$td/slacks.tsv" "$td/masks.bin" "$td/list"
cmp "$td/list" lower.txt
sha256sum "$td/slacks.tsv" "$td/masks.bin"
lean Catalog.lean -c "$td/Catalog.c"
leanc -O3 -o "$td/catalog" "$td/Catalog.c"
time "$td/catalog" "$td/slacks.tsv" "$td/masks.bin"
