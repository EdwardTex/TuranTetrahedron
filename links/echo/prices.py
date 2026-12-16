import pathlib, itertools
from collections import Counter


def sets(n, H):
    G = [[0] * n for _ in range(n)]
    for t in H:
        for i, j, k in itertools.permutations(t):
            G[i][j] |= 1 << k

    def enum(i):
        L = []

        def rec(A, T):
            if T == 0:
                if all(j == i or (A >> j & 1) or G[i][j] & A for j in range(n)):
                    L.append(A)
                return
            a = T & -T
            j = a.bit_length() - 1
            rec(A | a, (T ^ a) & ~G[i][j])
            rec(A, T ^ a)

        rec(0, (1 << n) - 1 - (1 << i))
        return L

    return [enum(i) for i in range(n)]


def solve(n, S, w):
    # Score each choice independently. Charge the loss only at the second endpoint.
    gain = [
        [3 * w[i] ** 2 * sum(w[j] for j in range(n) if a >> j & 1) for a in S[i]]
        for i in range(n)
    ]

    def cost(i, j):
        l, h = sorted((w[i], w[j]))
        return l * l * (3 * h - l)

    costTable = [[cost(i, j) for j in range(n)] for i in range(n)]
    memo = [{} for i in range(n)]

    def choices(i, r):
        if r not in memo[i]:
            memo[i][r] = sorted(
                [
                    (g - sum(costTable[i][j] for j in range(n) if (a & r) >> j & 1), a)
                    for a, g in zip(S[i], gain[i])
                ],
                reverse=True,
            )
        return memo[i][r]

    best = -1
    cert = None
    steps = 0

    def go(t, D, R, T):
        nonlocal best, cert, steps
        steps += 1
        if not T:
            if t > best:
                best = t
                cert = D.copy()
            return
        W = {i: choices(i, R[i]) for i in T}
        cap = t + sum(v[0][0] for v in W.values())
        if cap <= best:
            return
        i = min(T, key=lambda i: (sum(v == W[i][0][0] for v, _ in W[i]), len(W[i])))
        for v, s in W[i]:
            if cap - W[i][0][0] + v <= best:
                break
            D[i] = s
            go(t + v, D, [r | ((s >> j & 1) << i) for j, r in enumerate(R)], T - {i})
        D[i] = 0

    go(0, [0] * n, [0] * n, set(range(n)))
    return best, cert, steps


def fixed(n, H, w, D):
    Q = 6 * sum(w[x] * w[y] * w[z] for x, y, z in H)
    for i, j in itertools.combinations(range(n), 2):
        a, b = D[i] >> j & 1, D[j] >> i & 1
        if a and b:
            l, h = sorted([w[i], w[j]])
            Q += 3 * h * h * l + l**3
        else:
            Q += 3 * w[i] * w[j] * (a * w[i] + b * w[j])
    return Q


def read(root):
    for n, size, e in zip(
        range(3, 14),
        [1, 1, 1, 1, 4, 6, 2, 20, 40, 4, 138],
        [1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174],
    ):
        rows = pathlib.Path(root, f"{n}.dat").read_text().splitlines()
        assert len(rows) == size
        for j, row in enumerate(rows):
            H = {tuple(sorted(int(a, 16) for a in t)) for t in row.split()}
            assert len(H) == e and all(
                any(t not in H for t in itertools.combinations(u, 3))
                for u in itertools.combinations(range(n), 4)
            )
            yield n, j, H


if __name__ == "__main__":
    import sys

    assert __debug__
    counts = Counter()
    for n, j, H in read(sys.argv[1]):
        S = sets(n, H)
        w = [1] * n
        best, D, steps = solve(n, S, w)
        assert fixed(n, H, w, D) == 6 * len(H) + best
        counts[n, best, 5 * n**3 - 9 * (6 * len(H) + best)] += 1
        print(n, j, best, *D)
    print(sorted(counts.items()), file=sys.stderr)
