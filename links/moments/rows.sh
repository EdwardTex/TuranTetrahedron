#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
unset PYTHONOPTIMIZE
python3 -B ordered.py
lean Twins.lean
cd ../../fusion/formal
lake env lean "$root/Row.lean"
