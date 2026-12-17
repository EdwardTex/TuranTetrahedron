"""Five letters. Integer Fourier-Motzkin, including strict inequalities."""

from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from itertools import combinations_with_replacement as cw
from functools import lru_cache

V = tuple(range(5))
E = list(combinations(V, 2))
Q = list(combinations(V, 4))
P = list(permutations(V))


def graphs():
    seen = set()
    for bits in product((0, 1, 2), repeat=10):
        D = frozenset((i, j) if t == 1 else (j, i) for (i, j), t in zip(E, bits) if t)
        if D in seen or len({i for i, j in D}) < 5:
            continue
        seen.update(frozenset((p[i], p[j]) for i, j in D) for p in P)
        yield D


def row(pos, neg=(), strict=False):
    return (tuple(pos.count(i) - neg.count(i) for i in V), strict)


@lru_cache(None)
def feasible(rows):
    if not rows:
        return True
    if any(max(v, default=0) <= 0 and (s or min(v, default=0) < 0) for v, s in rows):
        return False  # remaining coordinates strictly positive
    rows = [(v, s) for v, s in rows if min(v, default=0) < 0]
    if not rows:
        return True
    j = min(
        range(len(rows[0][0])),
        key=lambda k: sum(v[k] > 0 for v, s in rows) * sum(v[k] < 0 for v, s in rows),
    )
    # Positivity of the eliminated coordinate must also enter the projection.
    unit = tuple(int(i == j) for i in range(len(rows[0][0])))
    rows.append((unit, True))
    parts = {t: [] for t in (-1, 0, 1)}
    for v, s in rows:
        a = v[j]
        parts[(a > 0) - (a < 0)].append((abs(a), v[:j] + v[j + 1 :], s))
    new = {(v, s) for a, v, s in parts[0]}
    for a, v, s in parts[1]:
        for b, w, t in parts[-1]:
            h = tuple(b * x + a * y for x, y in zip(v, w))
            d = gcd(*h) or 1
            new.add((tuple(x // d for x in h), s or t))
    return feasible(frozenset(new))


def search():
    count = Counter()
    for D in graphs():
        count["D"] += 1
        O = [tuple(k for k in V if (i, k) in D) for i in V]
        B = [(i, j) for i, j in E if j not in O[i] and i not in O[j]]
        if not B:
            continue
        op = [q for q in Q if all(len(set(q) & set(O[i])) <= 1 for i in q)]

        def choices(i, j):
            yield None
            for a, b in [(i, j), (j, i)]:
                if not any(a in q and b in q and set(q) & set(O[a]) for q in op):
                    continue
                for n in range(1, len(O[a]) + 1):
                    for u in range(int(n == 1), 2):
                        yield ((a, b), (n, u))

        for L in product(*(choices(i, j) for i, j in B)):
            J = dict(e for e in L if e)
            if not J:
                continue
            count["large"] += 1
            A = []
            for i in V:
                U = tuple(j for (a, j), (n, u) in J.items() if i == a and u)
                A.extend([row(O[i], (i,)), row(V, (O[i] + U) * 2)])
            for i, j in B:
                if (i, j) not in J and (j, i) not in J:
                    A.extend([row(O[k], (i, j)) for k in (i, j)])
            for (i, j), (n, u) in J.items():
                A.append(row(O[i], (j,) * n, n == 1))
                if n == len(O[i]):
                    A.extend(row((k,), (j,)) for k in O[i])
            if not feasible(frozenset(A)):
                continue
            count["weights"] += 1
            yield D, J
    print(
        "digraphs, layouts before and after weight tests",
        count["D"],
        count["large"],
        count["weights"],
    )
    assert count["D"] == 152 and count["weights"] == 1043


T = list(combinations(V, 3))


def sub(h, J):
    return tuple(e for e in J if set(e) <= set(h))


def values(B, J):
    return list(product(*(range(sum(J[e])) for e in B)))


def choices(h, D, J):
    B = sub(h, J)
    W = values(B, J)
    allbits = (1 << len(W)) - 1
    masks = {0, allbits}
    # all variable edges read by one table must have the same head
    for j in {b for a, b in B}:
        sel = [r for r, e in enumerate(B) if e[1] == j]
        if len(sel) == 2 and all(J[B[r]][1] for r in sel):
            groups = [[r] for r in sel]
        else:
            groups = [sel]
        for G in groups:
            cells = {}
            for x, y in enumerate(W):
                t = tuple(y[r] for r in G)
                cells[t] = cells.get(t, 0) | (1 << x)
            masks.update(
                sum(c)
                for r in range(1, len(cells))
                for c in combinations(cells.values(), r)
            )
    bad = set()
    for i in h:
        out = [(i, j) for j in h if j != i]
        if any(e not in D and e not in J for e in out):
            continue
        for x, y in product(range(len(W)), repeat=2):
            if any(W[x][r] != W[y][r] for r, e in enumerate(B) if i not in e):
                continue
            if all(
                e in D
                or W[x][B.index(e)] != W[y][B.index(e)]
                or W[x][B.index(e)] >= J[e][0]
                for e in out
            ):
                bad.add(1 << x | 1 << y)

    def good(mask):
        return all(mask & v != v for v in bad)

    masks = {m for m in masks if good(m)}
    for r, (i, j) in enumerate(B):
        (k,) = set(h) - {i, j}
        if (i, k) in D:
            n, u = J[i, j]
            O = sorted(l for a, l in D if i == a)

            def acts(m):
                return {y[r] for x, y in enumerate(W) if m >> x & 1}

            masks = {
                m for m in masks if len(acts(m)) <= 1 and all(a < n for a in acts(m))
            }
            if n == len(O):
                masks = {m for m in masks if acts(m) == {O.index(k)}}
    return masks


def plans(D, J):
    L = [
        (i, dict(zip(B, t)))
        for i in V
        for B in [[e for e in J if e[0] == i]]
        for t in values(B, J)
    ]
    n = len(L)
    F = {h: choices(h, D, J) for h in T}
    if any(not v for v in F.values()):
        return
    fixed = [0] * (n * n)
    varied = {h: {m: [0] * (n * n) for m in F[h]} for h in T}
    for x, y, z in cw(range(n), 3):
        (a, u), (b, v), (c, w) = L[x], L[y], L[z]
        if a == c:
            continue
        if a != b and b != c:
            h = (a, b, c)
            l = {**u, **v, **w}
            B = sub(h, J)
            r = values(B, J).index(tuple(l[e] for e in B))
            rows = [s for m, s in varied[h].items() if m >> r & 1]
        else:
            i, j, f, g = (a, c, u, v) if a == b else (c, a, v, w)
            e = i, j
            rows = (
                [fixed]
                if e in D or (e in J and (f[e] != g[e] or f[e] >= J[e][0]))
                else []
            )
        for i, j, k in permutations((x, y, z)):
            for row0 in rows:
                row0[n * i + j] |= 1 << k
    G = sorted(T, key=lambda h: len(F[h]))

    def visit(t):
        if t == len(G):
            yield fixed, L
            return
        h = G[t]
        for m, data in varied[h].items():
            pairs = [(r, x) for r, x in enumerate(data) if x]
            for r, x in pairs:
                fixed[r] |= x
            yield from visit(t + 1)
            for r, x in pairs:
                fixed[r] ^= x

    yield from visit(0)


@lru_cache(None)
def tests(n):
    return [
        (i * n + j, i * n + k, j * n + k, 1 << k)
        for i, j in cw(range(n), 2)
        for k in range(n)
    ]


def check(N, n):
    for a, b, c, bit in tests(n):
        if N[a] & bit:
            if N[b] & N[c] & N[a]:
                return 1
        elif not N[b] & N[c] & (N[a] | bit):
            return 2
    return 0


def inds(M, room, S=0):
    if not room:
        yield S
        return
    a = room & -room
    k = a.bit_length() - 1
    room ^= a
    yield from inds(M, room, S)
    if M[k] & a == 0:
        yield from inds(M, room & ~M[k], S | a)


def relations(N):
    Z = range(len(N))
    R = set()
    full = (1 << len(N)) - 1
    for i, j in cw(Z, 2):
        M = [a & b for a, b in zip(N[i], N[j])]
        A = N[i][j]
        for B in inds(M, full):
            if B & ~A:
                if not A & ~B:
                    return
                R.add((A & ~B, B & ~A))
    return frozenset(
        (tuple(((p >> i) & 1) - ((q >> i) & 1) for i in Z), False) for p, q in R
    )


def walk(N, n):
    rules = relations([N[i * n : i * n + n] for i in range(n)])
    assert rules is not None
    actions = [
        (
            sum(1 << i for i, x in enumerate(v) if x > 0),
            sum(1 << i for i, x in enumerate(v) if x < 0),
        )
        for v, _ in rules
    ]
    # Each move replaces a heavier set by a disjoint no-heavier one.
    for src in range(1 << n):
        seen = {src}
        paths = [[src]]
        for path in paths:
            s = path[-1]
            for l, r in actions:
                if l & s != l or r & s:
                    continue
                t = s ^ l ^ r
                if t in seen:
                    continue
                if t & src == src:
                    return path + [t]
                seen.add(t)
                paths.append(path + [t])
    raise AssertionError("no increasing containment")


if __name__ == "__main__":
    C = Counter()
    for D, J in search():
        for N, L in plans(D, J):
            c = check(N, len(L))
            C[c] += 1
            if not c:
                print("full", sorted(D), "labels", sorted(J.items()))
                print("neighborhood masks", N)
                print("nonincreasing mass", walk(N, len(L)))
    print("first failure (order dependent)", C)
    assert C[0] == 5 and sum(C.values()) == 306834
