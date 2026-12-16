"""Check the strict and weak versions on all 218 stored representatives."""
from itertools import combinations, permutations
from pathlib import Path
from collections import defaultdict

assert __debug__
def intersection(pool, forbidden):
    if not pool:
        return 0, 0
    x = pool & -pool
    pool ^= x
    take, common = intersection(pool & ~forbidden[x], forbidden)
    take += 1
    common |= x
    if pool.bit_count() < take:
        return take, common
    leave, rest = intersection(pool, forbidden)
    if take == leave:
        return take, common & rest
    return (take, common) if take > leave else (leave, rest)

stats = defaultdict(list)
for row in (Path(__file__).parent.parent/'valve'/'attained.txt').read_text().splitlines():
    n, index, *masks = map(int, row.split())
    V = range(n)
    O = [{j for j in V if a >> j & 1} for a in masks]
    I = [{j for j in V if i in O[j]} for i in V]

    def face(t):
        if any(len(set(t) & O[i]) == 2 for i in t):
            return False
        arcs = [(i, j, k) for i, j, k in permutations(t) if j in O[i]]
        if len(arcs) != 1:
            return len(arcs) > 1
        i, j, k = arcs[0]
        return not (I[i] & O[j] & O[k])

    edges = [t for t in combinations(V, 3) if face(t)]
    assert len(edges) == [1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174][n-3]
    links = [[0]*n for i in V]
    for t in edges:
        for x, y, z in permutations(t):
            links[x][y] |= 1 << z
    alpha = [intersection(((1<<n)-1) ^ (1<<x),
                          {1<<z:links[x][z] for z in V})[0] for x in V]
    def violations(strict):
        pairs = {(x,y) for x,y in combinations(V,2)
                 if links[x][y].bit_count()+strict <= max(alpha[x],alpha[y])}
        return sum(len(pairs.intersection(combinations(t,2))) >= 2 for t in edges)
    assert all(links[x][y].bit_count()+1 >= max(alpha[x],alpha[y])
               for x,y in combinations(V,2))
    assert violations(1) == 0
    stats[n].append(violations(0))
assert sum(map(len,stats.values())) == 218
for n, data in stats.items():
    print(n, len(data), sum(d>0 for d in data), max(data))

from itertools import product, combinations_with_replacement
from fractions import Fraction

def layers(k):
    V = range(3*k)
    def arc(x,y):
        return (y-x) % 3 == 1+(min(x,y)//3)%2
    def face(x,y,z):
        return not (x%3 == y%3 == z%3) and not any(
            arc(a,b) and arc(a,c) for a,b,c in ((x,y,z),(y,z,x),(z,x,y)))
    assert not any(all(face(*t) for t in combinations(q,3))
                   for q in combinations_with_replacement(V,4))
    d = {(x,y):sum(face(x,y,z) for z in V) for x,y in product(V,repeat=2)}
    for x in V:
        U = [z for z in V if not face(x,z,z)]
        conflict = {1<<y:sum(1<<z for z in U if face(x,y,z)) for y in U}
        assert intersection(sum(1<<z for z in U),conflict)[0] == k
    assert all((v == k) == (x == y) and v >= k for (x,y),v in d.items())
    p = Fraction(sum(d.values()), len(V)**3)
    b = Fraction(sum(v==k for v in d.values()), len(V)**2)
    assert p == Fraction(5,9) and b == Fraction(1,3*k)
    print("layers", k, "density", p, "tight", b)
for k in range(1,9):
    layers(k)
