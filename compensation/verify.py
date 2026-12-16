"""Independent witness and obstruction checks.  No solver required."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

edges = [0, 0, 0, 1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174]
counts = [0, 0, 0, 1, 1, 1, 1, 4, 6, 2, 20, 40, 4, 138]


def check(n, H, masks):
    V = range(n)
    assert len(H) == edges[n] and all(
        len(set(t)) == 3 and 0 <= t[0] < t[2] < n for t in H
    )
    assert len(masks) == n
    assert all(0 <= a < 1 << n and not a >> x & 1 for x, a in enumerate(masks))
    O = [{y for y in V if a >> y & 1} for a in masks]
    assert all(abs(3 * len(row) - n) < 3 for row in O)
    F = H | {tuple(sorted((x, x, y))) for x in V for y in O[x]}

    def h(*a):
        return tuple(sorted(a)) in F

    for Q in combinations_with_replacement(V, 4):
        assert not all(t in F for t in combinations(Q, 3))
    for a, b, c in combinations(V, 3):
        if (a, b, c) not in H:
            assert any(
                h(a, b, d) and h(b, c, d) and h(a, c, d) for d in set(V) - {a, b, c}
            )

    # Each fibre is defined by the unique outgoing arc into the same face.
    # Count only distinct positions in the finite witness test.
    def score(T):
        if any(len(O[x].intersection(T)) != 1 for x in V):
            return None
        A = [next(iter(O[x].intersection(T))) for x in V]
        if any(abs(3 * A.count(t) - n) >= 3 for t in T):
            return None
        loss = 0
        rev = 0
        for x, y in enumerate(A):
            missed = {z for z in V if z not in O[x] and z != x and not h(x, y, z)}
            if len(missed) > 1:
                return None
            loss += len(missed)
            M = {z for z in V if z != x and z not in O[x] and x not in O[z]}
            b = sum(not h(x, z, u) for z in M for u in O[x])
            paid = 2 * sum(
                h(x, y, z) and h(x, y, u) and h(y, z, u) for z, u in combinations(M, 2)
            )
            rev += 3 * b + paid - len(M) * (len(M) - 1)
        if rev < 0:
            return None
        return loss, T

    proofs = [s for T in sorted(H) if (s := score(T)) is not None]
    assert proofs
    loss, T = min(proofs)
    margin = 0
    budget = 0
    for x in V:
        M = {y for y in V if y not in O[x] and x not in O[y]}
        b = sum(not h(x, y, z) for y in M for z in O[x])
        e = sum(h(x, y, z) for y, z in product(M, repeat=2))
        budget += 3 * len(O[x]) ** 2 + len(M) ** 2 + 3 * b - e
        margin += 3 * b - e
    assert margin >= 0
    assert 6 * len(H) + 3 * sum(map(len, O)) + budget <= n**3
    assert (
        9 * (6 * len(H) + 3 * sum(map(len, O)) + 2 * n * sum(map(len, O)))
        <= 11 * n**3 + 54 * n * loss
    )
    return loss


def no_exact_cover(n, H):
    # For zero error, choosing an anchor determines the whole row.
    V = range(n)

    def edge(x, y, z):
        return tuple(sorted((x, y, z))) in H

    for T in H:
        rows = []
        for x in V:
            choices = []
            for y in T:
                if x == y:
                    continue
                O = {z for z in V if z != x and not edge(x, y, z)}
                if (
                    abs(3 * len(O) - n) < 3
                    and O.intersection(T) == {y}
                    and all(not edge(x, z, u) for z, u in combinations(O, 2))
                ):
                    choices.append(O)
            rows.append(choices)
        for R in product(*rows):
            if all(
                y not in R[x] or x not in R[y] for x, y in combinations(V, 2)
            ) and all(abs(3 * sum(y in row for row in R) - n) < 3 for y in T):
                return False
    return True


def obstruction(n, H):
    V = range(n)

    def edge(x, y, z):
        return tuple(sorted((x, y, z))) in H

    opts = []
    for x in V:
        opts.append(
            [
                set(t)
                for k in (3, 4)
                for t in combinations(set(V) - {x}, k)
                if all(not edge(x, y, z) for y, z in combinations(t, 2))
            ]
        )

    def search(O):
        i = len(O)
        if i < n:
            for S in opts[i]:
                if all(x not in S or i not in T for x, T in enumerate(O)):
                    yield from search(O + [S])
            return
        margins = []
        for x in V:
            M = {y for y in V if y != x and y not in O[x] and x not in O[y]}
            b = sum(not edge(x, y, z) for y in M for z in O[x])
            e = 2 * sum(edge(x, y, z) for y, z in combinations(M, 2))
            margins.append(3 * b - e)
        yield min(margins) >= 0, sum(margins) >= 0

    hist = Counter(search([]))
    return (
        sum(hist.values()),
        sum(v for (l, g), v in hist.items() if l),
        sum(v for (l, g), v in hist.items() if g),
    )


certs = iter(Path("orientations.txt").read_text().splitlines())
for n in range(3, 14):
    lines = Path(f"{n}.dat").read_text().splitlines()
    assert len(lines) == counts[n]
    losses = []
    for i, line in enumerate(lines):
        H = {tuple(sorted(int(x, 16) for x in s)) for s in line.split()}
        r, j, *masks = map(int, next(certs).split())
        assert (r, j) == (n, i)
        losses.append(check(n, H, masks))
        if n == 7 and i == 3:
            assert no_exact_cover(n, H)
            print("zero gap excluded with a balanced anchor face at n=7, index 3")
        if n == 10 and i in (16, 17):
            result = obstruction(n, H)
            print("obstruction", n, i, result)
            assert result == [(14256, 0, 12966), (10856, 0, 9769)][i - 16]
    print(n, edges[n], counts[n], "gaps", dict(sorted(Counter(losses).items())))
assert next(certs, None) is None
print("PASS", sum(counts))
