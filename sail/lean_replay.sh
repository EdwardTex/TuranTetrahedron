#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cp "$here"/{Check,Bound}.lean .
lean Bound.lean
lean Check.lean -c Check.c
leanc -O3 -o check Check.c
./check slacks.tsv
