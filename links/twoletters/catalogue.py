"""Compute the minimum distance to the target over every two-row segment."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'echo'))
from prices import read

def residual(A,B):
    C = [a-b for a,b in zip(A,B)]
    z = sum(x*x for x in C)
    d = -sum(x*y for x,y in zip(C,B))
    t = min(1,max(0,Q(d,z))) if z else 0
    return sum(y*y for y in B)-2*d*t+z*t*t

data = defaultdict(list)
for n,j,H in read(sys.argv[1]):
    A = [[-6*len(H)]*n for _ in range(n)]
    for e in H:
        for x,y in combinations(e,2):
            A[x][y] += n*n
            A[y][x] += n*n
    r = min(residual(a,b) for a,b in combinations(A,2))/Q(n**7)
    data[n].append(r)
    assert r > 0
assert sum(map(len,data.values())) == 218
print('n count min_R max_R')
for n,v in data.items():
    print(n,len(v),min(v),max(v))
