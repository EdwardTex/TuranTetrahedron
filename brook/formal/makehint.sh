#!/bin/bash
set -eu
python3 witness.py "$1"
g++ -O3 -march=native -fopenmp -std=c++17 hints.cpp -o hints
OMP_NUM_THREADS=8 ./hints "$1/data/k4_n7_tables.bin"
