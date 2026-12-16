#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
begin=$SECONDS
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
ref=55621b5a6453d3f10259356152d9dcf6bf6cc77c
cp -a "$here/upstream" "$work/upstream"
cd "$work/upstream"
echo "Upstream Brian Daley $ref"
cd verifier
export TURAN_DATA_DIR="$PWD/data" OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
mkdir data
echo "OpenMP threads $OMP_NUM_THREADS"
g++ --version | head -1
python3 -c 'import sys,numpy; print("Python",sys.version.split()[0],"NumPy",numpy.__version__)'
opts=(-std=c++20 -O3 -fopenmp -march=native -ftrapv)
make -s -j4 CXXFLAGS="${opts[*]}" verifiers
for tool in lab_n6 build_n7_catalog audit_n7_litmus; do
  "build/$tool" > "build/$tool.log"
done
# Expand only the validation set in Daley's second verifier, in a disposable checkout.
sed '/vector<int> test_hs(test_set.begin(), test_set.end());/a\    test_hs.resize(N7); for(int i = 0; i < N7; ++i) test_hs[i] = i;' src/hostile_audit_n7.cpp > build/all.cpp
g++ "${opts[@]}" build/all.cpp -o build/audit_all
g++ "${opts[@]}" -shared -fPIC "$here/scan.cpp" -o scan.so
export LEAN_REPLAY=1
python3 -u "$here/verify.py" "$here"
bash "$here/lean_replay.sh"
(cd "$here" && python3 witness.py)
echo "Check and replay elapsed $((SECONDS-begin)) s"
if [[ "${TIDE_AUDIT:-0}" != 0 ]];then bash "$here/formal/full.sh" "$PWD"; fi
