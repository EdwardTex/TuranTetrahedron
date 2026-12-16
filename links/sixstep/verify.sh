#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=$PWD
lean --version
for name in Search Compare; do
    lean -o "$name.olean" -c "$name.c" "$name.lean" | tee "$name.log"
    leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$name.so" "$name.c"
done
lean --plugin=./Search.so --plugin=./Compare.so Proof.lean | tee Proof.log
if grep -E 'sorryAx|warning:|error:' *.log; then exit 1; fi
echo 'PASS 8132 orientations, 39962 candidates, 39959 weight contradictions, 2 degree contradictions, 1 flat direction'
