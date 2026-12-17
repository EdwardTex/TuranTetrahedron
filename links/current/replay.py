"""Exact local checks, and the (7,7,3,1)/18 challenge on finite optimizers."""

from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path
from math import factorial
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "echo"))
from prices import read


def test():
    def cycle(a, b, c):
        return a * (1 - b) * c + (1 - a) * b * (1 - c)

    def d(i, j):
        if i == j:
            return 0
        if j - i == 2:
            return -1
        return 1

    for m in range(1, 12):
        p = Q(m, 12)
        constants = []
        for eps in [-Q(1, 12), 0, Q(1, 12)]:
            q = 0
            for word in combinations_with_replacement(range(3), 3):
                count = 6
                for u in Counter(word).values():
                    count //= factorial(u)
                q += count * cycle(
                    *(p + eps * d(i, j) for i, j in combinations(word, 2))
                )
            constants.append(q)
        # The first variation is cancelled by all external letters together.
        assert constants[0] + constants[2] == 2 * constants[1]
    print("Cyclic second difference zero for all 11 interior twelfths")
    for a, b, c, d, e, f in product([0, 1], repeat=6):
        if a * b + c * d + e * f:
            continue
        assert a * c + b * e + d * f <= 1
        if a == b == 0 and (c or e):
            assert d * f == 0
    print("64 arc assignments checked")
    for k in range(21):
        p = Q(k, 20)
        loss = 0
        for pr in (p, 1 - p):
            loss += pr * ((1 - pr) + (1 - pr) + pr)
        assert loss == 1 + 2 * p * (1 - p)
        assert (1 - 2 * p * (1 - p)) + loss + Q(3, 2) == Q(7, 2)
        assert (1 - 2 * p * (1 - p)) + Q(2, 3) * loss + Q(1, 2) >= 2
    print("Repeated-letter cost checked on 21 biases")

    # A saturation stress test. Enumerate integer partitions, not tables.
    def parts(t, m):
        if not t:
            yield ()
            return
        for j in range(min(t, m), 0, -1):
            if j * j > t * D // 3:
                continue
            for tail in parts(t - j, j):
                yield (j,) + tail

    cases = 0
    relaxed = 0
    for D in range(3, 37, 3):
        for v in parts(D, D):
            if 3 * sum(x * x for x in v) != D**2:
                continue
            cases += 1
            if len(v) == 3:
                assert v == (D // 3,) * 3
                continue
            # Even treating all smaller letters as XOR can only lose 1/2 of their cubes.
            if 63 * sum(x**3 for x in v) <= 8 * D**3:
                relaxed += 1
            for x in set(v):
                if 2 * x >= D or sum(y for y in v if y < x) != x:
                    continue
                if any(2 * y > x for y in v if y < x):
                    continue
                assert (
                    72 * sum(y**3 for y in v) - 9 * sum(y**3 for y in v if y <= x)
                    > 8 * D**3
                )
    print(
        "Saturation partitions (denominators up to 36):",
        cases,
        "nontrivial passing crude 7/2 bound:",
        relaxed,
    )


def catalogue(root):
    counts = Counter()
    first = None
    for n, index, H in read(root):
        if n < 6:
            continue
        D = [
            [n // 3 if i == j else sum(i in e and j in e for e in H) for i in range(n)]
            for j in range(n)
        ]

        def spreads():
            for u, v in combinations(range(n), 2):
                base = [7 * (r[u] + r[v]) for r in D]
                for i, j in combinations([a for a in range(n) if a not in (u, v)], 2):
                    for b, c in ((i, j), (j, i)):
                        row = [z + 3 * r[b] + r[c] for z, r in zip(base, D)]
                        yield max(row) - min(row), (u, v, b, c)

        delta, w = min(spreads())
        counts[n, delta] += 1
        if not delta and first is None:
            first = (n, index, w)
    print("Minimum corrected spread of (7,7,3,1), histogram:", sorted(counts.items()))
    print("First zero if present:", first)
    assert sum(counts.values()) == 215


if __name__ == "__main__":
    test()
    catalogue(sys.argv[1])
