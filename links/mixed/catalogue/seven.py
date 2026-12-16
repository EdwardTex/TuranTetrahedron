"""Exhaust all permitted row choices on the fourth seven-vertex representative."""
from itertools import combinations, permutations, product
from pathlib import Path
from collections import Counter

V = range(7)
H = set()
for s in Path("7.dat").read_text().splitlines()[3].split():
    H.update(permutations(map(int,s)))
assert len(H)==6*23
rows = [[S for r in (2,3) for S in combinations(V,r) if x not in S
         and not any((x,y,z) in H for y,z in combinations(S,2))] for x in V]
hist = Counter()
for O in product(*rows):
    if any(x in O[y] for x in V for y in O[x]):
        continue
    bad = 0
    for x in V:
        S = [y for y in V if x!=y and x not in O[y]]
        for t in combinations(S,3):
            if not all((x,y,z) in H for y,z in combinations(t,2)):
                continue
            if all(y not in O[x] for y in t):
                continue
            if any(j in O[i] and k in O[j] and i in O[k] for i,j,k in permutations(t)):
                continue
            bad += 1
    hist[bad] += 1
print("n=7 idx=3, noncyclic mixed triangles and numbers of orientations", sorted(hist.items()))
assert min(hist)>0
