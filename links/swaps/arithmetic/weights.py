"""Exhaust the four independent relation case and all denominators through 30."""

from itertools import combinations, product
from math import gcd
from fractions import Fraction as Q

import numpy as np


def ds(a):
    # 4x4 determinant by Laplace 2 rows
    b, c, d, e = a.transpose(1, 2, 0)

    def minors(x, y):
        return [x[i] * y[j] - x[j] * y[i] for i, j in combinations(range(4), 2)]

    return sum(
        u * v * s
        for u, v, s in zip(minors(b, c), reversed(minors(d, e)), [1, -1, 1, 1, -1, 1])
    )


V = [
    r
    for r in product([-1, 0, 1], repeat=5)
    if max(r) > 0 and min(r) < 0 and r > tuple(-i for i in r)
]
v = np.array(V, dtype=np.int64)
P = set()
for i in range(len(v) - 3):
    A = v[np.array([(i,) + t for t in combinations(range(i + 1, len(v)), 3)])]
    u = np.stack([ds(np.delete(A, j, axis=2)) * (-1) ** j for j in range(5)], axis=1)
    u = abs(u[(u > 0).all(1) | (u < 0).all(1)])
    P.update(map(tuple, np.sort(u // np.gcd.reduce(u, axis=1)[:, None], axis=1)))
assert len(P) == 113
U = Q(219783668420166481, 394408885067163152)


def parts(n, k, lo=1):
    if k == 1:
        if n >= lo:
            yield (n,)
    else:
        for a in range(lo, n // k + 1):
            for t in parts(n - a, k - 1, a):
                yield (a, *t)


S = set()
count = 0
for n in range(5, 31):
    for p in parts(n, 5):
        if gcd(*p) != 1:
            continue
        S.add(p)
        L = 5 * n * n // 9 + 1
        while Q(L, n * n) <= U:
            count += 1
            print(*p, L)
            L += 1

assert count == 1991 and P <= S and max(map(sum, P)) == 30
