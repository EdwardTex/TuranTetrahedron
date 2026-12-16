"""Generate integer inputs for the independent scalar check."""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("enable assertions")

rays = {key: tuple(int(i < end) for i in range(4)) for end, key in enumerate("ABCD", 1)}
cells = ["ABCD"]
for cell, x, y, mid in [
    ("ABCD", "B", "D", "E"),
    ("ABCE", "A", "C", "L"),
    ("ABLE", "A", "E", "N"),
    ("ABLN", "A", "N", "V"),
    ("ACDE", "A", "D", "M"),
    ("ACME", "A", "C", "L"),
    ("ALME", "A", "E", "N"),
    ("ALMN", "A", "M", "U"),
    ("ALUN", "A", "N", "V"),
]:
    cells.remove("".join(sorted(cell)))
    v = tuple(a + b for a, b in zip(rays[x], rays[y]))
    assert rays.setdefault(mid, v) == v
    cells.extend("".join(sorted(cell.replace(k, mid))) for k in (x, y))
T = sorted(
    {
        tuple(sorted(rays[k] for k in t))
        for cell in cells
        for t in combinations_with_replacement(cell, 3)
    }
)
assert len(T) == 92 and T[79] == (rays["E"],) * 3
B = [(10 * prod(map(sum, t)) - int(t[0] == t[1] == t[2] != rays["C"])) // 3 for t in T]
assert B[79] == 719


def w(t, u):
    return sum(a[u[0]] * b[u[1]] * c[u[2]] for a, b, c in permutations(t))


pairs = list(combinations(range(4), 2))
tri = list(combinations(range(4), 3))


def ind(t):
    a = [w(t, (i, i, j)) for p in pairs for i, j in (p, p[::-1])] + [
        w(t, g) for g in tri
    ]
    return a


def pairMasks():
    for m in range(0, 128, 2):
        if all(
            not all(m & (1 << (i * 4 + j * 2 + k)) for i, j, k in combinations(u, 3))
            for u in product([0, 1], repeat=4)
        ):
            yield m


masks = list(pairMasks())


def prep():
    with open("table.txt", "w") as o:
        print(len(T), file=o)
        for t, b in zip(T, B):
            print(*ind(t), b, file=o)
        print(*masks, file=o)


def rules():
    P = list(permutations(range(3)))
    for w4 in product(range(3), repeat=4):
        if len(set(w4)) != 3:
            continue
        binary = []
        other = 0
        for q in combinations(w4, 3):
            if len(set(q)) == 3:
                other |= 1 << P.index(q)
            else:
                p = tuple(sorted(set(q)))
                binary.extend(
                    (
                        list(combinations(range(3), 2)).index(p),
                        sum((x == p[1]) << (2 - i) for i, x in enumerate(q)),
                    )
                )
        yield binary + [other]


def full():
    for u in permutations(range(4)):
        z = 0
        for q in combinations(u, 3):
            s = tuple(sorted(q))
            z |= 1 << (6 * tri.index(s) + list(permutations(s)).index(q))
        yield z


if __name__ == "__main__":
    prep()
    with open("table.txt", "a") as o:
        for x in rules():
            print(*x, file=o)
        print(*full(), file=o)
    assert len(masks) == 32 and len(list(rules())) == 36 and len(set(full())) == 24
    print("cells", *sorted(cells))
    print("tests", len(T), "pair masks", len(masks))


def layers():
    # Two equal layers with opposite signs. Work with the six types,
    # allowing a type to occur several times on distinct vertices.
    def arrow(i, j):
        return (j - i) % 3 == (1 if min(i, j) < 3 else 2)

    def edge(*v):
        return len({i % 3 for i in v}) > 1 and not any(
            arrow(i, j) and arrow(i, k) for i, j, k in permutations(v)
        )

    t = range(6)
    assert all(
        not all(edge(*q) for q in combinations(v, 3)) for v in product(t, repeat=4)
    )
    d = [[sum(edge(i, j, k) for k in t) for j in t] for i in t]
    assert sum(map(sum, d)) == 120 and sum(v * v for row in d for v in row) == 420
    assert all(sum(row[i : i + 3]) == 10 for row in d for i in (0, 3))
    # -108 times the centered operator has spectrum 0,3,9 (twice each).
    m = [[10 - 3 * v for v in row] for row in d]

    def tr(a):
        return sum(a[i][i] for i in t)

    def shift(a, k):
        return [[a[i][j] - k * (i == j) for j in t] for i in t]

    def mul(a, b):
        return [[sum(a[i][k] * b[k][j] for k in t) for j in t] for i in t]

    assert tr(m) == 24 and tr(mul(m, m)) == 180
    assert mul(mul(m, shift(m, 3)), shift(m, 9)) == [[0] * 6 for _ in t]
    print("two layers: p=5/9, S=35/108, spectrum -1/12,-1/36,0 twice each")


if __name__ == "__main__":
    layers()
