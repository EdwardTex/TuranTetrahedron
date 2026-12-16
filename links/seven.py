"""List ordinary seven-vertex isomorphism classes from the rooted definition."""
from itertools import combinations, permutations
from inspect_links import pattern

V = range(7)
bits = [frozenset((i, j, k)) for k in V for i, j in combinations(range(k), 2)]
pairs = [(1, 2), (3, 4), (5, 6)]
cases = {
    "0": [],
    "1": [(0, 1)],
    "out": [(0, 1), (0, 2)],
    "in": [(1, 0), (2, 0)],
    "path": [(0, 1), (1, 2)],
    "order": [(0, 1), (0, 2), (1, 2)],
    "cycle": [(0, 1), (1, 2), (2, 0)],
}


def masks(name, arcs):
    E = {frozenset((0, i, j)) for A, B in combinations(pairs, 2) for i in A for j in B}
    E.update(frozenset((*pairs[i], t)) for i, j in arcs for t in pairs[j])
    assert len(E) == 12 + 2 * len(arcs)
    assert not any(all(frozenset(t) in E for t in combinations(Q, 3))
                   for Q in combinations(V, 4))
    G = {x: set(range(1, 7)) - set(A) for A in pairs for x in A}
    assert pattern(set(range(1, 7)), G, {tuple(sorted(t)) for t in E}) == name
    return {sum(1 << j for j, triple in enumerate(bits)
                if frozenset(p[i] for i in triple) in E) for p in permutations(V)}


if __name__ == "__main__":
    print("type faces minimum_mask labeled_count")
    used = set()
    for name, arcs in cases.items():
        orbit = masks(name, arcs)
        assert used.isdisjoint(orbit)
        used.update(orbit)
        print(name, 12 + 2 * len(arcs), min(orbit), len(orbit))
