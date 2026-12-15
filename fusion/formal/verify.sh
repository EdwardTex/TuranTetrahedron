#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get $(awk '$1=="import"{print $2}' Transfer.lean)
time lake env lean Transfer.lean
