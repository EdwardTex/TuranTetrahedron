#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
td="$(mktemp -d)"
trap 'rm -rf "$td"' EXIT
date -u
lean --version
python3 --version
g++ --version | head -1
cp cert.json "$td/"
export PRICEBIN="$td/price"
time g++ -O3 -std=c++20 -ftrapv -march=native outer.cpp -o "$PRICEBIN"
time g++ -O3 -std=c++20 -march=native enum.cpp -o "$td/enum"
time "$td/enum" joint.tsv "$td/rebuilt"
cmp tight.txt "$td/rebuilt"
time python3 -u check.py "$td"
time (lean Fusion.lean -c "$td/check.c" && leanc -O3 "$td/check.c" -o "$td/check")
time "$td/check" "$td/values.txt"
date -u
