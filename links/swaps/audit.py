"""Independent integer check of the five-letter bounds and the six-letter test."""

import re
from pathlib import Path
import numpy as np
from itertools import (
    combinations_with_replacement as cp,
    combinations,
    product,
    permutations,
)
import math


def hyper(k, l, n):
    # active first k, l plus. First allow every mixed active at 2/3 and no same sign.
    def allowed(t):
        return min(t) < l <= max(t)

    words = list(t for t in cp(range(n), 3) if len(set(t)) > 1 and max(t) >= k)
    con = set()
    for v in cp(range(n), 4):
        if max(v) < k:
            continue
        F = set(combinations(v, 3))
        if all(f in words or (max(f) < k and allowed(f)) for f in F):
            con.add(tuple(sorted(words.index(f) for f in F if f in words)))
    cons = [
        sum(1 << i for i in f)
        for f in sorted(con, key=len)
        if not any(set(g) < set(f) for g in con)
    ]
    return words, cons


def enum(words, cons):
    def gen(v, u, L):
        if not L:
            if all(
                any(b & (1 << i) and b & v == b ^ (1 << i) for b in cons)
                for i in range(len(words))
                if not v & (1 << i)
            ):
                yield v
            return
        b = min(L, key=lambda x: (x & ~u).bit_count())
        z = b & ~u
        while z:
            x = z & -z
            z -= x
            yield from gen(v ^ x, u, [c for c in L if c & x == 0])
            u |= x

    yield from gen((1 << len(words)) - 1, 0, cons)


def rays(k, l, n):
    return [
        tuple(int(x == i or x == j) for x in range(n))
        for i in range(l)
        for j in range(l, k)
    ] + [tuple(int(x == i) for x in range(n)) for i in range(k, n)]


def coeff(k, l, n, words, x, y, z):
    # target 3*6*5/9, score 3*6*p for each ordered word averaged trilinearly
    def six(t):
        return sum(u[t[0]] * v[t[1]] * w[t[2]] for u, v, w in permutations([x, y, z]))

    p = lambda t: 6 // math.prod(math.factorial(t.count(i)) for i in set(t))
    b = 10 * sum(x) * sum(y) * sum(z) - sum(
        2 * p(t) * six(t) for t in cp(range(k), 3) if min(t) < l <= max(t)
    )
    return [3 * p(t) * six(t) for t in words], b


def core(k, l, n):
    from numpy import array

    words, cons = hyper(k, l, n)
    L = list(enum(words, cons))
    D = array([[v >> i & 1 for i in range(len(words))] for v in L], dtype="int64")
    R = rays(k, l, n)

    def opt(x, y, z):
        c, b = coeff(k, l, n, words, x, y, z)
        assert 0 <= b < 10**12 and all(0 <= x < 10**12 for x in c)
        s = D @ array(c, dtype="int64")
        return b - max(s)

    return R, opt, len(L)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def split(R, i, j):
    v = add(R[i], R[j])
    return [R[:t] + [v] + R[t + 1 :] for t in (i, j)]


def check(k, l, text):
    R, opt, count = core(k, l, 5)
    if k == 0:
        R = [tuple(int(i <= j) for i in range(5)) for j in range(5)]
    source = iter(text)
    tests = set()

    def walk(r):
        c = next(source)
        if c == "-":
            for t in cp(r, 3):
                tests.add(tuple(sorted(t)))
            return 1
        assert c == "("
        i, j = int(next(source)), int(next(source))
        assert 0 <= i < j < len(r)
        n = sum(walk(child) for child in split(r, i, j))
        assert next(source) == ")"
        return n

    leaves = walk(R)
    assert next(source, None) is None
    low = min(opt(*t) for t in tests)
    assert low >= 0
    assert all(opt(x, y, z) > 0 for x, y, z in tests if x == y == z and sum(x[:k]) > 0)
    print(
        "active",
        k,
        "plus",
        l,
        "maximal",
        count,
        "cones",
        leaves,
        "tests",
        len(tests),
        "min slack",
        low,
        flush=True,
    )


plans = re.findall(r'\((\d),(\d),"([()0-9-]+)"\)', Path("Cuts.lean").read_text())
assert [(int(k), int(l)) for k, l, s in plans] == [
    (0, 0),
    (2, 1),
    (3, 1),
    (4, 1),
    (4, 2),
    (5, 1),
    (5, 2),
]
for k, l, s in plans:
    check(int(k), int(l), s)


def H(x, y, z):
    def arc(i, j, r):
        return (j - i) % 3 == (1 if r < 3 else 2)

    return int(
        len({i % 3 for i in [x, y, z]}) > 1
        and not (
            arc(x, y, x)
            and arc(x, z, x)
            or arc(y, x, x)
            and arc(y, z, y)
            or arc(z, x, x)
            and arc(z, y, y)
        )
    )


V = range(6)
rows = [[H(i, j, t) - H(j, i, t) for t in V] for i, j in combinations(V, 2)]
rows += [[H(t, i, j) - H(t, j, i) for t in V] for i, j in combinations(V, 2)]
assert all(sum(row[:3]) == sum(row[3:]) == 0 for row in rows)
assert all(not all(H(*f) for f in combinations(v, 3)) for v in product(V, repeat=4))
assert sum(H(*f) for f in product(V, repeat=3)) == 120


def det(a):
    return sum(
        (-1) ** sum(i > j for i, j in combinations(p, 2))
        * math.prod(a[i][p[i]] for i in range(4))
        for p in permutations(range(4))
    )


found = next(
    (ids, det([[rows[i][j] for j in (0, 1, 3, 4)] for i in ids]))
    for ids in combinations(range(30), 4)
    if det([[rows[i][j] for j in (0, 1, 3, 4)] for i in ids])
)
print("six letters: density 120/216, rank 4. Minor", found)
