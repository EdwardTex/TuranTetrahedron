"""Finite exact reoptimization. Each n <= 8 uses every vector from {1,2}^n."""

import sys
from prices import read, sets, solve, fixed
import itertools
from collections import Counter
from fractions import Fraction

assert __debug__
stats = Counter()
worst = {}
for n, j, H in read(sys.argv[1]):
    S = sets(n, H)
    W = (
        itertools.product((1, 2), repeat=n)
        if n <= 8
        else (
            tuple(a if i == v else b for i in range(n))
            for v in range(n)
            for a, b in [(1, 2), (2, 1)]
        )
    )
    for w in W:
        R, D, _ = solve(n, S, w)
        P = fixed(n, H, w, D)
        assert P == 6 * sum(w[x] * w[y] * w[z] for x, y, z in H) + R
        T = sum(w) ** 3
        assert 9 * P <= 5 * T, (n, j, w, D, P, T)
        stats[n, 9 * P == 5 * T] += 1
        worst[n] = max(worst.get(n, (0,)), (Fraction(P, T), j, w, tuple(D)))
for n in sorted(worst):
    print(
        n,
        "cases",
        stats[n, False] + stats[n, True],
        "equal",
        stats[n, True],
        "max",
        *worst[n]
    )
