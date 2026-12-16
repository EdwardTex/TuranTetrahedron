#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == --cache ]]; then
  mapfile -t modules < <(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' *.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
if test -z "${LEAN_PATH:-}"; then LEAN_PATH=$(lake env printenv LEAN_PATH); fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export LEAN_PATH="$d:$(python3 -c 'from pathlib import Path;import sys;print(":".join(str(Path(x).resolve())for x in sys.argv[1].split(":")))' "$LEAN_PATH")"
cp *.lean "$d/"
cd "$d"
date -u
lean --version
check_module() {
  local n="$1"
  lean -j2 -s 524288 -o "$n.olean" "$n.lean" >"$n.out" 2>&1 || { head -80 "$n.out"; return 1; }
  if grep -qE 'error:|warning:|sorryAx|panic|failed|admit' "$n.out"; then head -80 "$n.out"; return 1; fi
}
export -f check_module
check_module Types
check_module Common
check_module Board &
bo=$!
(check_module Gram && check_module Pay) &
gr=$!
seq 0 127 | xargs -P "${LOOM_JOBS:-8}" -I@ bash -ec 'check_module Check@'
date -u
check_module Full
wait "$gr"
wait "$bo"
check_module Bridge
check_module Clip &
cl=$!
check_module Sharp &
sh=$!
for m in Pivot Ridge Joint Local Lower Family; do check_module "$m"; done
wait "$sh"
wait "$cl"
for m in Board Gram Full Pay Bridge Clip Sharp Pivot Ridge Joint Local Lower Family; do cat "$m.out"; done
grep -q "'Loom.paired' depends" Bridge.out
grep -q "'Loom.Tie.sharp' depends" Sharp.out
grep -q "'Loom.Ridge.localBound' depends" Local.out
grep -q "'Loom.Ridge.Witness.strict' depends" Lower.out
grep -q "'Loom.contract' depends" Clip.out
grep -q "'Loom.Ridge.Family.scaled' depends" Family.out
test "$(find . -name '*.olean' |wc -l)" -eq 143
echo 'PASS 143 modules'
date -u
