"""Exact integer comparisons on the cyclic 11-type example. No dependencies."""
from itertools import product, combinations

V = range(11)
M = [42, 1925, 234, 981, 1000, 917, 1372, 1086, 1402, 1082, 1986]
I = [0, 10, 5]
S = [{0, 2, 4}, {8, 10, 6}, {1, 3, 5}]
next_type = dict(zip(I, [10, 5, 0]))


def old(i, j, k):
    return (M[(j-i) % 11] >> ((k-i) % 11)) & 1


def new(i, j, k):
    for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
        if a == b and a in I:
            return int(c != a and (c in S[I.index(a)] or c == next_type[a]))
    return old(i, j, k)


def form(f, a, b, c):
    return sum(a[i]*b[j]*c[k]*f(i, j, k) for i, j, k in product(V, repeat=3))


def sylvester(D):
    # Matrix of -Q on e_i-e_10. Bareiss elimination with positive leading minors.
    A = [[D[i][10]+D[10][j]-D[i][j]-D[10][10] for j in range(10)] for i in range(10)]
    minors = [1]
    for k in range(10):
        p = A[k][k]
        assert p > 0
        for i in range(k+1, 10):
            for j in range(k+1, 10):
                v = p*A[i][j]-A[i][k]*A[k][j]
                assert v % minors[-1] == 0
                A[i][j] = v//minors[-1]
        minors.append(p)
    return minors[1:]


for i, s in zip(I, S):
    assert s & set(I) == {i}
    assert not any(old(i, x, y) for x in s for y in s | {next_type[i]})
R = [[int(x in s) - old(i, i, x) for x in V] for i, s in zip(I, S)]
assert all(sum(row) == 0 for row in R)
assert all(sum(col) == 0 for col in zip(*R))
one = [1]*11
v = [0, 2, 0, -1, 2, 1, -2, 0, 0, 0, -2]
assert sum(v) == 0
assert [sum(a*b for a, b in zip(v, r)) for r in R] == [0, -6, 6]
matrices = []
for f, q, b, value in [(old, -20, 36, 5460), (new, 2, 15, 5571)]:
    for i, j, k in product(V, repeat=3):
        assert f(i, j, k) == f(j, i, k) == f(j, k, i)
        if f(i, j, k):
            assert not any(f(i, j, l) and f(i, k, l) and f(j, k, l) for l in V)
    D = [[sum(f(i, j, z) for z in V) for j in V] for i in V]
    matrices.append(D)
    assert all(sum(row) == 63 for row in D)
    assert form(f, v, v, one) == q and form(f, v, v, v) == b
    w = [2 + x for x in v]
    assert form(f, w, w, w) == value
    print(f.__name__, 'Q', q, 'cubic', b, 'numerator', value)
print('positive leading minors', sylvester(matrices[0]))

count = 0
for k in range(1, 6):
    for pos in combinations(V, k):
        for neg in combinations(sorted(set(V)-set(pos)), k):
            count += 1
            terms = [(i, 1) for i in pos] + [(i, -1) for i in neg]
            Q, Q1 = [sum(a*b*D[i][j] for i, a in terms for j, b in terms) for D in matrices]
            correction = sum(sum(a*r[i] for i, a in terms)**2 for r in R)
            assert 3*Q+correction <= 0 and Q1 <= 0
assert count == 25652
print('nonzero signed unit directions', count)
