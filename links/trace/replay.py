"""Check finite witnesses. The stored costs use lcm(1,...,13) as a multiplier."""

import sys
from pathlib import Path
from itertools import combinations, permutations, product
from fractions import Fraction
from math import lcm
from collections import Counter

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "echo"))
from prices import read

assert __debug__
parts = iter((here / "partitions.txt").read_text().splitlines())
cert = iter((here.parent / "cover" / "choices.txt").read_text().splitlines())
S = lcm(*range(1, 14))
counts = Counter()
for n, j, H in read(sys.argv[1]):
    r, i, v, a, *G = map(int, next(parts).split())
    x, y, *L = map(int, next(cert).split())
    assert (n, j) == (r, i) == (x, y) and 1 <= len(G) <= 3

    def bits(t):
        assert 0 < t < 1 << n
        return [k for k in range(n) if (t >> k) & 1]

    assert sorted(k for g in G for k in bits(g)) == list(range(n))
    D = [[0] * n for _ in range(n)]
    for t in H:
        for x, y in combinations(t, 2):
            D[x][y] += 1
            D[y][x] += 1
    for x, m in enumerate(L[:n]):
        assert x not in bits(m)
        assert all(
            tuple(sorted((x, y, z))) not in H for y, z in combinations(bits(m), 2)
        )
    assert v == sum(
        S // len(bits(g)) * sum(D[x][y] for x in bits(g) for y in bits(g)) for g in G
    )
    assert v <= a == S * sum(len(bits(t)) for t in L[:n])
    counts[len(G)] += 1
assert not list(parts) and not list(cert) and sum(counts.values()) == 218
print("groups used:", sorted(counts.items()))

# Cycle with three alternating layers, sampled with repetitions.
V = list(product(range(3), range(3)))


def arc(u, v):
    return (v[1] - u[1]) % 3 == 1 + min(u[0], v[0]) % 2


def hit(t):
    return len({x[1] for x in t}) > 1 and not any(
        arc(x, y) and arc(x, z) for x, y, z in permutations(t)
    )


assert all(not all(hit(s) for s in combinations(t, 3)) for t in product(V, repeat=4))
L = [[[int(hit((x, y, z))) for z in V] for y in V] for x in V]
assert sum(sum(map(sum, m)) for m in L) == 405
for m in L:
    assert (
        max(
            len(u)
            for n in range(10)
            for u in combinations(range(9), n)
            if not any(m[i][j] for i in u for j in u)
        )
        == 3
    )
A = [[15 - 3 * sum(r) for r in m] for m in L]
assert sum(A[i][i] for i in range(9)) == 54
# Exact elimination with diagonals as pivots. No row swaps are needed.
B = [[Fraction(x) for x in r] for r in A]
pivots = []
for i in range(9):
    p = B[i][i]
    if p == 0:
        assert not any(B[i][i:])
        continue
    assert p > 0
    pivots.append(p)
    for j in range(i + 1, 9):
        f = B[j][i] / p
        for k in range(i, 9):
            B[j][k] -= f * B[i][k]
assert len(pivots) == 6
print("three layers: 405/729, link independence 3/9, positive pivots", *pivots)
