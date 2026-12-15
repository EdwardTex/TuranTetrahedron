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
echo 'Generalized FDF checks passed'
