"""Test the three-link inequality including repeated types, with integer counts."""

from fractions import Fraction
from itertools import product, combinations_with_replacement, combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def audit(n, H, A):
    # A[x] is the vertex attached to the class of x, with distinct class labels here.
    V = range(n)
    assert len(set(A)) <= 3
    R = [[not H(x, A[x], y) for y in V] for x in V]

    def wedge(x, y, z):
        return R[x][y] and R[x][z]

    m = p = s = 0
    for x, y, z in product(V, repeat=3):
        mono = A[x] == A[y] == A[z]
        h = H(x, y, z)
        overlap = R[x][y] if mono else wedge(x, y, z) and wedge(y, z, x)
        m += mono
        p += h
        s += int(wedge(x, y, z) and not h) - int(overlap)
    assert p + 3 * s + m <= n**3 and 9 * m >= n**3
    return s, p


def layers(k):
    n = 3 * k

    def arc(x, y):
        return (y // k - x // k) % 3 == (1 if x % k + y % k < k else 2)

    def H(x, y, z):
        return len({x // k, y // k, z // k}) > 1 and not any(
            arc(i, j) and arc(i, l) for i, j, l in ((x, y, z), (y, z, x), (z, x, y))
        )

    A = [((x // k + 1) % 3) * k for x in range(n)]
    assert not any(
        all(H(*t) for t in combinations(q, 3))
        for q in combinations_with_replacement(range(n), 4)
    )
    s, p = audit(n, H, A)
    assert 9 * s == n**3 and 9 * p == 5 * n**3


for k in range(1, 11):
    layers(k)
print("Ten layered tables attain the three-link bound.")
# For each stored orientation, select a balanced face minimizing the row gaps.
for n in range(3, 14):
    data = Path(f"{n}.dat").read_text().splitlines()
    vals = []
    for rec in Path("orientations.txt").read_text().splitlines():
        r, j, *masks = map(int, rec.split())
        if r != n:
            continue
        V = range(n)
        O = [{y for y in V if w >> y & 1} for w in masks]
        edges = {tuple(sorted(int(c, 16) for c in t)) for t in data[j].split()}
        F = edges | {tuple(sorted((x, x, y))) for x in V for y in O[x]}

        def H(*t):
            return tuple(sorted(t)) in F

        options = []
        for T in edges:
            if not all(len(row.intersection(T)) == 1 for row in O):
                continue
            A = [next(iter(row.intersection(T))) for row in O]
            if any(abs(3 * A.count(y) - n) >= 3 for y in T):
                continue
            gaps = [sum(z not in O[x] and not H(x, A[x], z) for z in V) for x in V]
            if max(gaps) <= 1:
                options.append((sum(gaps), T, A))
        gap, T, A = min(options)
        s, p = audit(n, H, A)
        vals.append(Fraction(s, n**3))
        # Replacing the original arcs by the raw rows can affect at most
        # 2*gap*n oriented overlap terms. The positive terms cannot decrease.
        assert s >= sum(len(row) ** 2 for row in O) - 2 * gap * n
    print(n, len(vals), min(vals), max(vals))
