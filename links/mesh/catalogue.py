from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "echo"))
from prices import read

from itertools import combinations
from collections import Counter
from math import gcd


def small(M, S):
    k = S[-1]
    A = [[M[i][j] + M[k][k] - M[i][k] - M[k][j] for i in S[:-1]] for j in S[:-1]]
    d = 0
    while A:
        p = A.pop()
        a = next((i for i in range(len(p)) if p[i]), None)
        if a is None:
            continue
        d += 1
        if d > 4:
            return False
        for i, r in enumerate(A):
            if r[a]:
                v = [p[a] * x - r[a] * y for x, y in zip(r, p)]
                g = gcd(*v) or 1
                A[i] = [x // g for x in v]
    return True


def find(M):
    n = len(M)
    R = list(map(sum, M))
    for m in range(n, 0, -1):
        for S in combinations(range(n), m):
            if 2 * n * m * sum(R[i] for i in S) - m * m * sum(R) <= n * n * sum(
                M[i][j] for i in S for j in S
            ) and small(M, S):
                return m, S
    return 0, ()


C = Counter()
for n, j, H in read(sys.argv[1]):
    M = [
        [sum(a in t and b in t for t in H) if a != b else n // 3 for a in range(n)]
        for b in range(n)
    ]
    m, S = find(M)
    C[n, m] += 1
print(sorted(C.items()))
assert C == {
    (3, 3): 1,
    (4, 4): 1,
    (5, 5): 1,
    (6, 6): 1,
    (7, 7): 4,
    (8, 0): 6,
    (9, 9): 2,
    (10, 0): 19,
    (10, 10): 1,
    (11, 0): 40,
    (12, 9): 1,
    (12, 12): 3,
    (13, 0): 138,
}
for k in range(2, 7):
    n = 3 * k
    j = 0
    arc = lambda x, y: (y - x) % 3 == 1 + min(x // 3, y // 3) % 2
    H = [
        t
        for t in combinations(range(n), 3)
        if len({i % 3 for i in t}) > 1 and max(sum(arc(i, x) for x in t) for i in t) < 2
    ]
    M = [
        [sum(a in t and b in t for t in H) if a != b else n // 3 for a in range(n)]
        for b in range(n)
    ]
    m, S = find(M)
    assert m == min(9, n)
    print("alternating", n, m, S)
