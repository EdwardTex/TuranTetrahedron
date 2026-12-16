"""Check the dynamic five-type example directly on all binary bands and orders."""

from itertools import combinations, product
from fractions import Fraction
from math import comb
from prices import sets, solve

assert __debug__
V = range(5)
H = {(0, i, j) for i, j in combinations(range(1, 5), 2)}
assert solve(5, sets(5, H), [1] * 5)[0] == 27


def choose(x, high):
    if x == 0:
        return {1}
    if x <= 2 or high:
        return set(V) - {0, x}
    return {0}


def face(t):
    (i, a), (j, b), (k, c) = t  # already in descending order of priority
    if i == j == k:
        return False
    if i == j:
        return k in choose(i, a)
    if i == k:
        return j in choose(i, a)
    if j == k:
        return i in choose(j, b) and j not in choose(i, a)
    return 0 in (i, j, k)


for h in range(5):
    for t in product(V, repeat=4):
        q = list(zip(t, [1] * h + [0] * (4 - h)))
        assert not all(face(s) for s in combinations(q, 3))
total = 0
for h in range(4):
    total += comb(3, h) * sum(
        face(list(zip(t, [1] * h + [0] * (3 - h)))) for t in product(V, repeat=3)
    )
assert total == 36 * 8 + 220
print(
    "five-type star: static optimum",
    Fraction(36 + 27, 125),
    "two bands",
    Fraction(total, 8 * 125),
)
