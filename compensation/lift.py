from itertools import combinations, product
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def run(r, base):
    L = r**3

    def lines(j, a):
        return j * r + a

    def H(x, y, z):
        if len({x, y, z}) < 3:
            return False
        if len({x[0], y[0], z[0]}) == 3:
            return tuple(sorted((x[0], y[0], z[0]))) in base
        for (i, a, u), (k, b, v), (j, c, w) in [(x, y, z), (y, z, x), (z, x, y)]:
            if i == k:
                return i != j and a != b and u + b * lines(j, c) == v + a * lines(j, c)
        raise AssertionError

    # Enumerate nontrivial slots once for each repeated cluster and target tag.
    gain = 0
    for i in range(r):
        C = list(product([i], range(r), range(L)))
        used = {}
        for j, c in product(range(r), range(r)):
            if j == i:
                continue
            point = (j, c, 0)
            s = lines(j, c)
            fibres = {}
            for x in C:
                fibres.setdefault(x[2] - s * x[1], []).append(x)
            assert len(fibres) <= 2 * L
            for cell in fibres.values():
                for x, y in combinations(cell, 2):
                    assert H(x, y, point) and x[1] != y[1]
                    assert (x, y) not in used
                    used[x, y] = (j, c)
                    gain += L
        for x, y in combinations(C, 2):
            if x[1] == y[1]:
                continue
            d = abs(y[1] - x[1])
            b = abs(x[2] - y[2])
            if (
                b % d == 0
                and b // d < r * r
                and (x[2] - y[2]) * (x[1] - y[1]) >= 0
                and b // d // r != i
            ):
                assert used[x, y] == divmod(b // d, r)
    n = r * r * L
    E = len(base) * (r * L) ** 3 + gain
    for q in combinations(range(r), 4):
        assert not all(t in base for t in combinations(q, 3))
    closed = r * sum(
        (L - (b - a) * s) * L
        for a, b in combinations(range(r), 2)
        for s in range(r * r)
    )
    assert gain == closed * (r - 1) // r
    print(
        r,
        n,
        len(base),
        gain,
        Fraction(6 * E, n**3),
        "independence upper",
        r * L - 1 + 2 * (r - 1) * L,
        flush=True,
    )


for r in range(3, 7):
    T = Path("%d.dat" % r).read_text().splitlines()[0].split()
    run(r, {tuple(sorted(map(int, t))) for t in T})
