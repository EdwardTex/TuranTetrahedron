"""Exhaustive link check on the compensation catalogue. Vertices are 0-based."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def has_split(vertices, edges):
    """A clique meeting every triangle, with no size restriction."""
    triangles = [frozenset(t) for t in combinations(vertices, 3)
                 if all(p in edges for p in combinations(t, 2))]

    def search(chosen, left):
        if not left:
            return True
        return any(all(tuple(sorted((v, w))) in edges for w in chosen)
                   and search(chosen + (v,), [t for t in left if v not in t])
                   for v in left[0])
    return search((), triangles)


def pattern(W, neighbors, faces):
    pairs = sorted({tuple(sorted(W - neighbors[x])) for x in W})
    assert len(pairs) == 3
    arcs = []
    for i, a in enumerate(pairs):
        for j, b in enumerate(pairs):
            if i == j:
                continue
            bits = {tuple(sorted(a + (v,))) in faces for v in b}
            if len(bits) != 1:
                return None
            if True in bits:
                arcs.append((i, j))
    assert all((y, x) not in arcs for x, y in arcs)
    assert all(tuple(sorted((x, y, z))) not in faces
               for x in pairs[0] for y in pairs[1] for z in pairs[2])
    if len(arcs) < 2:
        return str(len(arcs))
    U, V = (len(set(S)) for S in zip(*arcs))
    if len(arcs) == 2:
        return 'out' if U == 1 else 'in' if V == 1 else 'path'
    return 'cycle' if U == 3 else 'order'


def count_six(vertices, edges, faces, kinds):
    # Deg 4 on six vertices means that the complement is a perfect matching.
    # Deg 2 means C6 or two triangles. The latter has a triangle at vertex 0.
    neighbors = {v: set() for v in vertices}
    for v, w in edges:
        neighbors[v].add(w)
        neighbors[w].add(v)
    two = octa = 0
    for six in combinations(vertices, 6):
        W = set(six)
        d = len(neighbors[six[0]] & W)
        if d not in (2, 4) or any(len(neighbors[v] & W) != d for v in six[1:]):
            continue
        if d == 4:
            octa += 1
            kinds[pattern(W, neighbors, faces)] += 1
        else:
            two += tuple(sorted(neighbors[six[0]] & W)) in edges
    return two, octa


def run():
    orders = [1, 1, 1, 1, 4, 6, 2, 20, 40, 4, 138]
    sizes = [1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174]
    with open("roots.txt", "w") as out:
        print("n index maximum_codegree good_roots split_roots two_triangles octahedra patterns", file=out)
        for n, count, size in zip(range(3, 14), orders, sizes):
            lines = Path(f"{n}.dat").read_text().splitlines()
            assert len(lines) == count
            hist = Counter()
            totals = Counter()
            failed = 0
            for index, line in enumerate(lines):
                V = list(range(n))
                faces = {tuple(sorted(int(i, 16) for i in t)) for t in line.split()}
                assert len(faces) == size and faces <= set(combinations(V, 3))
                assert all(any(t not in faces for t in combinations(Q, 3))
                           for Q in combinations(V, 4))
                cap = max(Counter(p for t in faces for p in combinations(t, 2)).values())
                assert 3 * cap <= 2 * n - 1
                good = split = two = octa = 0
                kinds = Counter()
                for x in V:
                    S = [y for y in V if y != x]
                    E = {tuple(y for y in t if y != x) for t in faces if x in t}
                    a, b = count_six(S, E, faces, kinds)
                    good += (a + b == 0) << x
                    split += has_split(S, E) << x
                    two += a
                    octa += b
                assert good and (split & ~good) == 0
                hist[good.bit_count()] += 1
                failed += not split
                totals.update(kinds)
                print(n, index, cap, good, split, two, octa, octa - kinds[None], file=out)
            print(n, count, sorted(hist.items()), "no split", failed, dict(totals))


if __name__ == "__main__":
    run()
