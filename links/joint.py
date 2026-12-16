"""A seven-vertex instance where joint cycle insertion beats every pair change."""
from itertools import combinations, permutations
from math import comb

V = range(7)
def read(s):
    return {tuple(map(int, t)) for t in s.split()}

H = read("015 016 023 025 026 034 035 045 046 125 126 134 135 136 145 146 234 236 246 256 356 456")
D = read("01 12 13 20 24 30 41 52 60")
A = read("012 013 124")
B = read("015 126")
G = H - B | A
assert all((j, i) not in D for i, j in D)
assert A.isdisjoint(H) and B <= H and len(H) == 22 and len(G) == 23
assert all((i,j) not in D or (i,k) not in D for t in H for i,j,k in permutations(t))
def arcs(t):
    return {(i,j) for i,j in permutations(t,2) if (i,j) in D}
assert all(len(arcs(t)) == 3 for t in A)
assert all(len(arcs(t)) == 1 for t in B)
assert all(not ((i,j) in D and (i,k) in D) for t in A for i,j,k in permutations(t))
def legal(F):
    return all(not set(combinations(Q,3)) <= F for Q in combinations(V,4))
assert legal(H) and legal(G)
for t in sorted(A):
    blockers = {}
    for x in set(V)-set(t):
        old = set(combinations(sorted((*t,x)),3))-{t}
        if old <= H:
            blockers[x] = sorted(old & B)
            assert blockers[x]
    print(t, blockers)
for i,j in combinations(V,2):
    old = {t for t in H if i in t and j in t}
    pool = [tuple(sorted((i,j,x))) for x in V if x not in (i,j)]
    # Every larger improvement would have an improvement by exactly one as a subset.
    assert all(not legal((H-old)|set(s)) for s in combinations(pool,len(old)+1))
def code(F):
    return sum(1 << (i+comb(j,2)+comb(k,3)) for i,j,k in F)
print("All 21 pairs optimal. Colex codes", code(H), code(G))

# Test the separate cyclic example. Each missing cycle has two forced choices,
# one per blocker. They are disjoint between cycles.
from trap import H as face, V as labels

def directed(t):
    return {(i,j) for i,j in permutations(t,2) if face(i,i,j)}

C = [t for t in combinations(labels,3) if not face(*t) and len(directed(t)) == 3
     and len({i for i,j in directed(t)}) == 3]
used = set()
for t in C:
    N = set()
    for x in set(labels)-set(t):
        old = set(combinations(sorted((*t,x)),3))-{t}
        if all(face(*s) for s in old):
            b, = [s for s in old if len(directed(s)) == 1]
            N.add(b)
    assert len(N) == 2 and N.isdisjoint(used)
    used.update(N)
assert len(C) == 11 and len(used) == 22
print("11-type table with diagonal arrows: 11 missing cycles, 22 disjoint choices")
