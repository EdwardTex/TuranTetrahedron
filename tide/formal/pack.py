import sys
from pathlib import Path
n = 0
with open(sys.argv[1], 'rb') as f, open('table.lo','wb') as a, open('table.gap','wb') as b:
  for row in f:
    x, y = map(int,row.split())
    a.write((x-1).to_bytes(32,'little'))
    b.write((y-x-1).to_bytes(32,'little'))
    n += 1
assert n == 1295600
