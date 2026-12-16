"""Rebuild the 218 stored representatives and intersect all optimal rows."""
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
    cores = {}
    for x, y in combinations(V, 2):
        pool = (1 << n)-1-(1 << x)-(1 << y)
        size, core = intersection(pool, {1 << z: links[x][z] & links[y][z] for z in V})
        assert size == links[x][y].bit_count() and core & ~links[x][y] == 0
        cores[x, y] = cores[y, x] = core
    hist = [0]*4
    for x, y, z in edges:
        hist[sum(cores[i, j] >> k & 1 for i, j, k in ((x,y,z),(y,z,x),(z,x,y)))] += 1
    assert hist[:2] == [0, 0]
    stats[n].append(hist[2])
for n, data in stats.items():
    print(n, len(data), min(data), max(data), data.count(0))
assert sum(map(len, stats.values())) == 218
