"""Check saturated faces and their exceptional pairs on the regenerated catalogues."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def inspect(edges, n):
    V = set(range(n))
    # Pair data are independent of the third anchor.
    data = {}
    for b,c in combinations(V, 2):
        N = {x for x in V if frozenset([b,c,x]) in edges}
        R = sum(frozenset([b,x,y]) in edges and frozenset([c,x,y]) in edges
                for x,y in combinations(V - N, 2))
        data[frozenset([b,c])] = (len(N), R)
    best = None
    optimum = None
    for T in edges:
        profile = [data[T-{a}] for a in T]
        value = sum((d-1)**2 - 2*r for d,r in profile)
        optimum = value if optimum is None else max(optimum, value)
        cells = {}
        for x in V - T:
            missing = [i for i in T if (T - {i}) | {x} not in edges]
            if len(missing) != 1:
                break
            cells[x] = missing[0]
        else:
            bad = 0
            for x, y in combinations(cells, 2):
                links = {i for i in T if frozenset([i, x, y]) in edges}
                assert len(links) <= 2
                if cells[x] == cells[y] and len(links) == 2:
                    assert links == T - {cells[x]}
                    bad += 1
            assert sum(r for d,r in profile) == bad
            assert sum(d - 1 for d,r in profile) == 2*(n-3)
            best = bad if best is None else min(best, bad)
    return best, 3*optimum - 4*(n-3)**2


total = Counter()
for n in range(3, 14):
    hist = Counter()
    offsets = Counter()
    for line in Path(f"{n}.dat").read_text().splitlines():
        edges = {frozenset(int(c, 16) for c in word) for word in line.split()}
        B, offset = inspect(edges, n)
        hist[B] += 1
        offsets[offset] += 1
    assert offsets == Counter({(2 if n % 3 else 0) - 6*b: z for b,z in hist.items()})
    total.update(hist)
    print(n, sorted(hist.items()), "offsets", sorted(offsets.items()))
assert total == {0: 204, 1: 13, 2: 1}
print("All orders", sorted(total.items()))

# Even allowing nonfaces and repeated anchors, some types have no centre.
masks = [42, 1925, 234, 981, 1000, 917, 1372, 1086, 1402, 1082, 1986]


def face(i, j, k):
    return masks[(j-i) % 11] >> ((k-i) % 11) & 1


def misses(T):
    return sum(not any(all(face(T[i], T[j], x) for j in range(3) if i != j)
                       for i in range(3)) for x in range(11))


m = min(map(misses, combinations_with_replacement(range(11), 3)))
assert m == 2
print("Minimum unsupported types in the eleven-type table", m)

def score(H, n, i, j):
    N = {x for x in range(n) if H(i,j,x)}
    r = sum(H(i,x,y) and H(j,x,y) for x in set(range(n))-N for y in set(range(n))-N)
    return len(N)**2 - r


def best_face(H, n):
    P = [[score(H, n, i, j) for i in range(n)] for j in range(n)]
    return max(P[i][j]+P[j][k]+P[k][i] for i,j,k in
               combinations_with_replacement(range(n), 3) if H(i,j,k))


v = best_face(face, 11)
print("Maximum pair score sum in the trap", v, "/ 121")
assert v == 130 and 3*v < 4*121

for k in range(1, 11):
    def arc(x, y):
        return (y//k-x//k) % 3 == (1 if x%k+y%k < k else 2)

    def layer(x, y, z):
        return len({x//k, y//k, z//k}) > 1 and not any(
            arc(i,j) and arc(i,l) for i,j,l in [(x,y,z),(y,z,x),(z,x,y)])

    assert best_face(layer, 3*k) == 12*k*k
print("The ten layered tables have maximum 4/3.")
