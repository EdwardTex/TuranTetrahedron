#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-3}" THREADS="${THREADS:-8}"
python3 -u verify.py
python3 -u verify.py --comparison
for file in Dense.lean Aggregate.lean BarrierNumbers.lean; do
    echo "Checking $file"
    lean "$file"
done
echo 'All checks passed'
