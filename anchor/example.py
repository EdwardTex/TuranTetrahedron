"""Exhaust the k=17 type table, including repeated positions."""
from itertools import combinations_with_replacement, product
from fractions import Fraction


def cyclic(x, y, z):
    if len({x, y, z}) == 3:
        return True
    return any(i == j and (i+1) % 3 == k for i,j,k in ((x,y,z),(x,z,y),(y,z,x)))


def build(m):
    k = 4*m+1
    blocks = range(k)
    core = [(0, i, c, 0) for i, c in product(blocks, range(3))]
    groups = [[(1, i, c, t) for c, t in product(range(3), range(2))] for i in blocks]
    labels = core + sum(groups, [])

    def face(x, y, z):
        # Labels are sorted with core labels first.
        a, b, c = x[1], y[1], z[1]
        if not z[0]:
            return cyclic(x[2], y[2], z[2])
        if not y[0]:
            return c not in (a, b) and cyclic(x[2], y[2], z[2])
        if not x[0]:
            return b == c and (a == b or cyclic(x[2], y[2], z[2]))
        if a == c or len({a, b, c}) == 3:
            return False
        p, q, s = (x,y,z) if a == b else (y,z,x)
        d = (s[1]-p[1]) % k
        forward = d <= 2*m
        if p[3] == q[3]:
            return (p[3] == s[3]) == forward
        return not forward or s[3] != int(d > m)

    return labels, len(core), lambda i, j, l: face(*sorted([labels[i], labels[j], labels[l]]))


def check(m):
    k = 4*m+1
    labels, core, face = build(m)
    V = range(len(labels))
    links = [[0]*len(V) for _ in V]
    total = 0
    for i, j, l in combinations_with_replacement(V, 3):
        if face(i, j, l):
            total += 1
            for x, y, z in ((i,j,l), (j,l,i), (l,i,j)):
                links[x][y] |= 1 << z
                links[y][x] |= 1 << z
    A = (1 << core)-1
    for i, j in product(V, repeat=2):
        mask = links[i][j]
        assert mask == links[j][i]
        base = 1 + (labels[i][2] != labels[j][2])
        assert (mask & A).bit_count() <= (k-1)*base + 3
        while mask:
            l = (mask & -mask).bit_length()-1
            assert links[i][l] >> j & 1
            assert not (links[i][j] & links[i][l] & links[j][l])
            mask &= mask-1
    counts = [sum((links[x][y] & (63 << (core+6*i))).bit_count()
                  for i in range(k) for y in range(core+6*i, core+6*i+6)) for x in V]
    assert set(counts[:core]) == {20*k+16}
    assert set(counts[core:]) == {45*(k-1)//2}
    assert min(counts) == 20*k+16
    assert all(sum((links[x][y] & A).bit_count() for y in range(core)) ==
               5*(k-labels[x][0])**2 for x in V)
    print('k', k, 'types', len(labels), 'unordered faces with repeats', total)
    print('averaged response', Fraction(counts[0],36*k), Fraction(counts[-1],36*k))


if __name__ == '__main__':
    check(4)
