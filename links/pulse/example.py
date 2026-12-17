"""Exact checks for ordered signs. Colors are residues modulo three."""

from itertools import combinations, product


def sign(i):
    return 1 if i < 3 else -1


def edge(i, j, k):
    a = (i, j, k)
    if len({v % 3 for v in a}) == 1:
        return 0
    return int(
        not any(
            all((a[y] - a[x] - sign(a[min(x, y)])) % 3 == 0 for y in range(3) if x != y)
            for x in range(3)
        )
    )


letters = range(6)
for word in product(letters, repeat=4):
    assert sum(edge(*t) for t in combinations(word, 3)) <= 3
for s in product((0, 3), repeat=3):
    assert (
        sum(edge(*[x + y for x, y in zip(s, c)]) for c in product(range(3), repeat=3))
        == 15
    )
print("1296 legal four-letter words; 15/27 faces for every ordered sign triple")


def a(i, j):
    return sum(edge(i, j, k) for k in letters)


def b(i, j):
    return sum(edge(i, k, j) for k in letters)


def c(i, j):
    return sum(edge(k, i, j) for k in letters)


for f in (a, b, c):
    assert all(sum(f(i, j) for j in letters) == 20 for i in letters)
for i, j in product(letters, repeat=2):
    assert a(i, j) == a(j, i) and c(i, j) == c(j, i)
    assert b(i, j) + b(j, i) - a(i, j) - c(i, j) == (3 * (i == j) - 1) * (
        i // 3 == j // 3
    )
print("36 M = diag(3I-J,3I-J); four positive eigenvalues 1/12")
# Every possible weak ordering of two positions and the third layer.
for s in product((0, 3), repeat=3):
    for t, u, r in product(range(3), repeat=3):
        for i, j in product(range(3), repeat=2):
            h3 = 0
            for k in range(3):
                word = [s[l] + z for l, z in sorted(((t, i), (u, j), (r, k)))]
                h3 += edge(*word)
            eq = (i - sign(s[min(t, r)]) - j + sign(s[min(u, r)])) % 3 == 0
            assert 5 - 3 * h3 == 3 * eq - 1
print("1944 conditional codegree identities including layer ties")
