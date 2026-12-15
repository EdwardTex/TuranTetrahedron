from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from decimal import Decimal, getcontext
from pathlib import Path

S = 10**35
t = 6145060058718480382347043902
V = range(7)
ind = {
    tuple(sorted((i, j, k))): n
    for n, (i, j, k) in enumerate(
        (i, j, k) for k in V for i, j in combinations(range(k), 2)
    )
}


def mask(v):
    return [ind[tuple(sorted(tr))] for tr in combinations(v, 3)]


def bits(q, pos):
    return sum((q >> i & 1) << j for j, i in enumerate(pos))


C = list(combinations(range(5), 3))
P = [
    [C.index(tuple(sorted(t))) for t in combinations((0,) + p, 3)]
    for p in permutations(range(1, 5))
]


@lru_cache(None)
def canon(q):
    return min(bits(q, pos) for pos in P)


splits = []
for i, j in combinations(V, 2):
    for z in V:
        if z in (i, j):
            continue
        splits.append(
            (mask([z] + sorted(set(V) - {i, j, z})), ind[tuple(sorted((i, j, z)))])
        )


def rows():
    for line in open("joint.tsv"):
        i, m, l, h = map(int, line.split())
        a = 557460049 * h - 10**9 * l + t * m.bit_count()
        b = 10**9 * (h - l) + 35 * t
        A = Counter()
        B = Counter()
        for pos, e in splits:
            k = canon(bits(m, pos))
            B[k] += 1
            A[k] += m >> e & 1
        yield i, a, b, A, B
