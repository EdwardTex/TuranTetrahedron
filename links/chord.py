"""Unrooted six-vertex tests and a four-type obstruction to free cycle filling."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from seven import cases, masks, bits

triples = list(combinations(range(6), 3))
B = {}
for kind in ("1", "in", "path"):
    for p in permutations(range(6)):
        E = {tuple(sorted((p[2*i], p[2*i+1], p[2*j+a])))
             for i, j in cases[kind] for a in range(2)}
        code = sum(1 << i for i, t in enumerate(triples) if t in E)
        assert B.setdefault(code, kind) == kind
assert Counter(B.values()) == {"1": 90, "path": 90, "in": 45}

# Optional five-vertex sufficient conditions, complements of Razborov H2 and H3.
def five(F):
    if len(F) == 1:
        return "R3"
    if len(F) == 2 and len(set(F[0]) & set(F[1])) == 1:
        return "R2"

def six(H, lookup):
    return B.get(sum(1 << i for i, t in enumerate(lookup) if t in H))

total, classes = Counter(), Counter()
for n in range(5, 14):
    tables = [[tuple(s[i] for i in t) for t in triples]
              for s in combinations(range(n), 6)]
    found, hits = Counter(), Counter()
    rows = Path(f"{n}.dat").read_text().splitlines()
    for row in rows:
        H = {tuple(sorted(int(a, 16) for a in t)) for t in row.split()}
        vals = Counter(six(H, table) for table in tables)
        for s in combinations(range(n), 5):
            vals[five([t for t in combinations(s, 3) if t in H])] += 1
        vals.pop(None, None)
        found.update(vals)
        hits.update(vals.keys())
    total.update(found)
    classes.update(hits)
    print(n, len(rows), "occurrences", sorted(found.items()), "classes", sorted(hits.items()))
assert total == {"R3": 88, "1": 24} and classes == {"R3": 34, "1": 22}

# 0=x, 1=y, 2=z, 3=u. Diagonal pairs implement the indicated arrows.
D = {(0, 3), (1, 2), (2, 3), (3, 1)}
def face(t, after=False):
    i, j, k = sorted(t)
    if i == j:
        return (i, k) in D
    if j == k:
        return (j, i) in D
    return (i, j, k) != ((0, 1, 2) if after else (1, 2, 3))

seven = {s: k for k, d in cases.items() for s in masks(k, d)}
seen = []
for n in range(4, 8):
    for s in combinations_with_replacement(range(4), n):
        F = [t for t in combinations(range(n), 3) if face([s[i] for i in t])]
        if n == 4:
            assert len(F) < 4 and sum(face(t, True) for t in combinations(s, 3)) < 4
        if n == 5:
            assert not five(F)
        if n == 6:
            assert not six(set(F), triples)
        if n == 7:
            code = sum(1 << i for i, t in enumerate(bits) if tuple(sorted(t)) in F)
            if code in seven:
                seen.append((s, seven[code]))
assert seen == [((0, 1, 1, 2, 2, 3, 3), "cycle")]
print("All repeated-type tests passed. Seven:", seen)
for raw in ([2, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 2]):
    w = [Fraction(m, sum(raw)) for m in raw]
    def density(after):
        return sum(w[i]*w[j]*w[k] for i, j, k in product(range(4), repeat=3)
                   if face((i, j, k), after))
    p, r = density(False), density(True)
    assert r-p == 6*w[1]*w[2]*(w[3]-w[0])
    print(raw, p, "->", r, "gain", r-p)
