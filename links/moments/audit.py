"""Integer checks for the two six-type tests in the note."""
from itertools import combinations, permutations, product

V = range(6)
triples = list(product(V, repeat=3))


def star(i, j, k):
    # The first two vertices are the centres.  Each selects one balanced cut.
    a, b, c = sorted((i, j, k))
    if b < 2 or a >= 2:
        return 0
    side = {2, 3} if a == 0 else {2, 4}
    return int((b in side) != (c in side))


def arc(i, j):
    return (j-i) % 3 == (1 if min(i, j) < 3 else 2)


def stair(i, j, k):
    if i % 3 == j % 3 == k % 3:
        return 0
    return int(not any(arc(x, y) and arc(x, z) for x, y, z in permutations((i, j, k))))


def coeff(s):
    r = [1]
    for a in s:
        r = [x + a*y for x, y in zip(r + [0], [0] + r)]
    return r


def test(H, f, density, squared, m, delta):
    assert all(H(*t) == H(*s) for s in triples for t in permutations(s))
    assert all(sum(H(*t) for t in combinations(s, 3)) <= 3 for s in product(V, repeat=4))
    p = [0]*4
    S = [0]*5
    d = [[0]*6 for _ in V]
    K = [[0]*6 for _ in V]
    for i, j, k in triples:
        if H(i, j, k):
            d[i][j] += 1
            K[i][j] += f[k]
            for a, x in enumerate(coeff([f[i], f[j], f[k]])):
                p[a] += x
            for l in V:
                if H(i, j, l):
                    for a, x in enumerate(coeff([f[i], f[j], f[k], f[l]])):
                        S[a] += x
    assert sum(f) == 0 and all(sum(x*y for x, y in zip(row, f)) == 0 for row in d)
    assert p == [density, 0, 0, 0] and S == squared
    M = [[sum(f[k]*d[i][k]*d[j][k] for k in V) for j in V] for i in V]
    assert max(map(abs, sum(M, []))) == m
    assert max(map(abs, sum(K, []))) == delta
    print(H.__name__, '216p', p, '1296S', S, 'max |216B|', m, 'max |6K|', delta)


test(star, [1, -1, 0, 0, 0, 0], 48, [88, 0, 8, 0, 0], 0, 1)
test(stair, [1, 1, 1, -1, -1, -1], 120, [420, 0, 24, 0, -12], 2, 1)
