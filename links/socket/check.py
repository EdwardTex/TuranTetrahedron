"""Independent integer checks for the 21-class example (Python 3.10+)."""
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction
from functools import cache

assert __debug__
N = 21
V = range(N)
O = {1, 2, 4, 12, 14, 15, 18}
seeds = [(1, 3), (1, 5), (1, 9), (1, 10), (1, 11), (1, 13), (1, 16), (1, 17), (1, 19), (2, 5), (2, 6), (2, 7), (2, 8), (2, 11), (2, 16), (2, 17), (3, 8), (3, 10), (3, 12), (3, 13), (3, 14), (3, 16), (4, 8), (4, 10), (4, 11), (4, 13), (5, 12), (6, 12), (6, 13), (6, 14), (7, 14)]
F = {tuple(sorted((i, (i+a) % N, (i+b) % N))) for a, b in seeds for i in V}
assert len(F) == 637

@cache
def H(x, y, z):
    if x == y:
        return (z-x) % N in O
    if x == z:
        return (y-x) % N in O
    if y == z:
        return (x-y) % N in O
    return tuple(sorted((x, y, z))) in F

A = {0, 2, 6, 9, 10, 13, 14, 17, 19, 20}
B = {2, 6, 7, 8, 9, 11, 17, 19, 20}

def edit(t):
    # 21 denotes an active vertex of type zero.
    if 21 in t:
        if 4 in t:
            return t.count(21) == 1 and sum(t)-25 in A
        if 5 in t:
            return t.count(21) == 1 and sum(t)-26 in B
    return H(*(x % N for x in t))

assert not (O & {N-x for x in O})
assert all(any((y-x) % N in O for x, y in product(t, repeat=2)) for t in F)
assert H(0, 10, 11) and 1 in O and O.isdisjoint({10, 11})
for q in combinations_with_replacement(range(22), 4):
    assert not all(edit(t) for t in combinations(q, 3))
added, lost = [], []
for t in combinations_with_replacement(range(22), 3):
    if H(*(x % N for x in t)) != edit(t):
        (added if edit(t) else lost).append(t)
print("added", added, "lost", lost)
lost.remove((4, 21, 21))
assert len(added) == 7 and len(lost) == 6
assert all(len(set(t)) == 3 and 0 not in t and 21 in t for t in added+lost)

def supports(clash, pool):
    yield set()
    while pool:
        x = pool.pop()
        for s in supports(clash, {y for y in pool if not clash(x, y)}):
            yield s | {x}

menu = list(supports(lambda x, y: H(0, x, y), set(V)-{0}))
assert O in menu and max(len(s) for s in menu if not s <= O) == 5
Q = [sum(H(0, i, j) for j in V) for i in V]
assert Q == [7 if i == 0 else 9 if i in (5, 10, 11, 16) else 10 for i in V]
assert all(sum(H(0, i, j) for j in V if j not in (0, i)) == 9+(i in (8, 13))
           for i in range(1, N))
print("Q", Q, "density", Fraction(sum(Q), N*N))
for i in range(11):
    def conflict(x, y):
        return H(0, x, y) and H(i, x, y)

    def capacity(s, m):
        return sum(min(1 if conflict(x, x) else m, m-(x == 0)-(x == i)) for x in s)

    old = {j for j in V if H(0, i, j)}
    assert all(not conflict(x, y) for x, y in product(old, repeat=2))
    opts = list(supports(conflict, set(V)))
    assert max(map(len, opts)) == len(old)
    for m in (1, 2) if i else (2,):
        assert max(capacity(s, m) for s in opts) == capacity(old, m)
    print("offset", i, "supports", len(opts), "max size", len(old))
    if i in (4, 5):
        proposed = A if i == 4 else B
        assert proposed in opts and all(not conflict(x, x) for x in proposed)
        assert len(proposed) == len(old) and proposed & {0, i} == old & {0, i}

# Exact finite gain of duplicating P, deleting R, using the fixed oriented rows.
def gain(P, R):
    labels = [i for i in V if i not in R]+list(P)
    return sum(H(*t) for t in combinations(labels, 3))-len(F)

P, R = (0, 1, 3), (6, 19, 20)
print("opposite gains", gain(P, R), gain(R, P))
assert gain(P, R) == 1
print("PASS")
