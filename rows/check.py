"""Independent witness checks and exact tests of the shifted-diagonal family."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def check_catalogue(rows):
    it = iter(rows)
    assert next(it) == "n index total worst worst_at_min_total A B C"
    orders = [1, 1, 1, 1, 4, 6, 2, 20, 40, 4, 138]
    sizes = [1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174]
    all_losses = Counter()
    for n, number, size in zip(range(3, 14), orders, sizes):
        data = Path(f"{n}.dat").read_text().splitlines()
        assert len(data) == number
        losses = Counter()
        for idx, line in enumerate(data):
            faces = {frozenset(int(i, 16) for i in t) for t in line.split()}
            V = set(range(n))
            assert all(len(t) == 3 and t <= V for t in faces)
            assert len(faces) == size
            assert all(any(frozenset(t) not in faces for t in combinations(Q, 3))
                       for Q in combinations(V, 4))
            order, index, loss, worst, secondary, *masks = map(int, next(it).split())
            assert (order, index) == (n, idx)
            assert len(masks) == 3 and sum(masks) == 2**n - 1
            parts = [{i for i in V if m >> i & 1} for m in masks]
            assert set.union(*parts) == V
            assert [len(X) for X in parts] == [(n + i)//3 for i in range(3)]
            gaps = [min(sum(frozenset([x, y, z]) not in faces
                            for z in Z - {x, y}) for Z in (X, Y))
                    for X, Y in combinations(parts, 2) for x in X for y in Y]
            assert max(gaps) == worst == secondary <= 1 and sum(gaps) == loss
            losses[loss] += 1
        print(n, number, sorted(losses.items()))
        all_losses.update(losses)
    assert next(it, None) is None
    assert sum(all_losses.values()) == 218 and all_losses[0] == 184


def diagonal(k):
    # One-based ranks. Entries on the added diagonal belong to matrix 0.
    V = list(product(range(3), range(1, k + 1)))
    def arc(x, y):
        i, r = x
        j, s = y
        if j == (i+1) % 3:
            return r+s <= k+1+(i == 0)
        return i != j and r+s > k+1+(j == 0)

    def face(x, y, z):
        return (len({x[0], y[0], z[0]}) > 1 and
                not (arc(x, y) and arc(x, z) or arc(y, z) and arc(y, x)
                     or arc(z, x) and arc(z, y)))

    from itertools import combinations_with_replacement
    assert all(not all(face(*t) for t in combinations(Q, 3))
               for Q in combinations_with_replacement(V, 4))
    assert all(face(x, y, z) for x, y, z in product(V, repeat=3)
               if arc(x, y) and x[0] == z[0])
    degrees = {x: sum(face(x, y, z) for y in V for z in V) for x in V}
    assert sum(degrees.values()) == 15*k**3 - 6*(k-1)
    assert sum(degrees[0, r] - 5*k*k for r in range(1, k+1)) == (k-1)*(k-3)


if __name__ == "__main__":
    check_catalogue(Path("cuts.txt").read_text().splitlines())
    for k in range(1, 13):
        diagonal(k)
    print("PASS witnesses and diagonal family for k = 1..12")
