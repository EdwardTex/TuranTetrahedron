"""All possible paired leaf labels in the 11-type cyclic local optimum."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

V = range(11)
M = [42, 1925, 234, 981, 1000, 917, 1372, 1086, 1402, 1082, 1986]


def H(x, y, z):
    return (M[(y-x) % 11] >> ((z-x) % 11)) & 1


for i, j, k in product(V, repeat=3):
    assert H(i, j, k) == H(i, k, j) == H(j, k, i)
    assert not any(H(i, j, k)*H(i, j, z)*H(i, k, z)*H(j, k, z) for z in V)
assert sum(H(*t) for t in product(V, repeat=3)) == 693

# Translation lets us fix the root label as 0. A pair may use one label
# twice. Two identical multisets cannot occupy distinct parts, since their
# nonedge would also have to be an edge.
counts = Counter()
pairs = [s for s in combinations_with_replacement(V, 2) if not H(0, *s)]
for blocks in combinations(pairs, 3):
    if not all(H(0, i, j) for s, t in combinations(blocks, 2) for i, j in product(s, t)):
        continue
    if any(H(*s, t[0]) != H(*s, t[1]) for s, t in product(blocks, repeat=2) if s != t):
        continue
    arcs = [(s, t) for s, t in product(blocks, repeat=2) if s != t and H(*s, t[0])]
    counts[len(arcs), len({x for x, _ in arcs}), len({y for _, y in arcs})] += 1
assert counts == {(2, 1, 2): 7, (3, 3, 3): 3, (2, 2, 2): 1}
assert all(not H(0, i, i) for i in [1, 2, 7])
assert all(H(0, i, j) for i, j in combinations([1, 2, 7], 2))
assert H(1, 1, 2) and H(2, 2, 7) and H(7, 7, 1)
print("Cyclic trap at root 0, unordered label multisets:", sorted(counts.items()))
