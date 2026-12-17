"""Exact disjoint packings for outer codegree-sum spread zero and one."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "echo"))
from prices import read


def test(n, H):
    D = [[sum(i in e and j in e for e in H) for j in range(n)] for i in range(n)]
    L = [[] for i in range(n)]
    for k in (3, 4, 5):
        for t in combinations(range(n), k):
            z = [sum(D[i][j] for i in t) for j in range(n) if j not in t]
            delta = max(z, default=0) - min(z, default=0)
            if delta <= 1:
                L[t[0]].append((sum(1 << i for i in t), delta, k))

    @lru_cache(None)
    def opt(mask, b, k):
        if mask == 0:
            return 0
        bit = mask & -mask
        best = opt(mask ^ bit, b, k)
        for m, d, r in L[bit.bit_length() - 1]:
            if d <= b and r <= k and m & mask == m:
                best = max(best, 1 + opt(mask ^ m, b, k))
        return best

    return tuple(opt((1 << n) - 1, b, k) for b in (0, 1) for k in (3, 5))


def main(root):
    data = Counter()
    first = None
    for n, i, H in read(root):
        row = test(n, H)
        data[n, row] += 1
        if row[1] == 0 and first is None:
            first = (n, i)
    assert sum(data.values()) == 218
    assert sum(a for (n, row), a in data.items() if row[1] == 0) == 87
    assert sum(a for (n, row), a in data.items() if row[2] < row[3]) == 6
    print("First graph with no exact group:", first)
    for n in range(3, 14):
        rows = sorted((r, k) for (m, r), k in data.items() if m == n)
        assert all(6 * r[2] + 1 >= n for r, k in rows)
        print(n, rows)


if __name__ == "__main__":
    main(sys.argv[1])
