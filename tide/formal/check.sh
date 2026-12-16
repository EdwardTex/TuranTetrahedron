#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == "--cache" ]];then
  mapfile -t modules < <(awk '$1=="import"{print $2}' Transfer.lean|sort -u)
  lake exe cache get "${modules[@]}"
fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
lake env lean --version
for file in Transfer; do
  time lake env lean "$file.lean" | tee "$d/$file"
  if grep -E 'sorryAx|sorry|admit|native_decide' "$d/$file"; then exit 1;fi
done
test "$(grep -c 'depends on axioms' "$d/Transfer")" = 9
test "$(grep -c "Tide.tetrahedron_of_rows" "$d/Transfer")" = 1
