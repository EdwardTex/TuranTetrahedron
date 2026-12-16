from itertools import permutations, combinations
from pathlib import Path
from prices import read, fixed
from collections import defaultdict
import sys

assert __debug__
here = Path(__file__).parent
book = iter((here / "witnesses.txt").read_text().splitlines())
cover = iter((here.parent / "cover" / "choices.txt").read_text().splitlines())
stats = defaultdict(list)
with open(sys.argv[2], "w") as file:
    print(
        "import Catalogue\nopen Echo\nset_option maxRecDepth 5000\nset_option maxHeartbeats 6000000",
        file=file,
    )
    for n, j, H in read(sys.argv[1]):
        r, i, b, *D = map(int, next(book).split())
        a, k, *L = map(int, next(cover).split())
        assert (r, i) == (n, j) == (a, k) and len(D) == n and len(L) == 2 * n
        G = [0] * n
        for t in H:
            for x, y, z in permutations(t):
                G[x] |= 1 << (n * y + z)
        for x in range(n):
            assert 0 <= D[x] < 1 << n and not D[x] >> x & 1
            c = L[n + x]
            assert 0 <= c < 1 << n and not c >> x & 1
            assert not any(
                G[x] >> (n * i + t) & 1
                for i, t in combinations([y for y in range(n) if D[x] >> y & 1], 2)
            )
            assert all(
                any(not G[x] >> (n * i + t) & 1 for i, t in combinations(u, 2))
                for u in combinations(
                    [y for y in range(n) if y != x and not c >> y & 1], 3
                )
            )
        assert b + 6 * len(H) == fixed(n, H, [1] * n, D)
        stats[n].append((b, sum(s.bit_count() for s in L[n:])))
        print(
            f"theorem case_{n}_{j} : check {n} {b} #{D} #{G} = true := by decide +kernel",
            file=file,
        )
    print("#print axioms case_13_137", file=file)
assert not list(book) and not list(cover) and sum(map(len, stats.values())) == 218
for n, R in stats.items():
    p = min(x for x, y in R)
    t = max(y for x, y in R)
    assert p >= 3 * t
    print(n, len(R), p, t, p - 3 * t)
