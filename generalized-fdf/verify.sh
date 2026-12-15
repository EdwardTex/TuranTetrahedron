#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  --cache)
    # Download only the Mathlib imports of this project and their dependencies.
    mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^Mathlib(\.|$)/ {print $2}' GeneralizedFDF/*.lean | sort -u)
    lake exe cache get "${modules[@]}"
    ;;
  "") ;;
  *) echo 'Usage ./verify.sh [--cache]' >&2; exit 2 ;;
esac
lake env lean --version
lake build GeneralizedFDF
lake env lean Audit.lean
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake env lean --run Render.lean "$out"
for fig in turan fdf generalized; do
  cmp "figures/$fig.svg" "$out/$fig.svg"
done
echo "All three home-page diagrams match the verified tables"
echo 'Generalized FDF checks passed'
