"""Verify small-graph invariants from text files, using only Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
COUNTS = (1, 1, 1, 1, 4, 6, 2, 20, 40, 4, 138)
FACES = (1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174)


def graphs(n, directory=HERE):
    rows = (directory / f'{n}.dat').read_text().splitlines()
    assert len(rows) == COUNTS[n - 3]
    for line in rows:
        faces = {tuple(sorted(int(c, 16) for c in token)) for token in line.split()}
        assert len(faces) == len(line.split()) == FACES[n - 3]
        assert all(len(e) == 3 and e[0] < e[1] < e[2] < n for e in faces)
        yield faces


def forced(n, faces, x, y):
    """Return the intersection of all largest independent sets as a bit mask."""
    rest = [i for i in range(n) if i not in (x, y)]
    adj = [0] * n
    for u, v in combinations(rest, 2):
        if all(tuple(sorted((root, u, v))) in faces for root in (x, y)):
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    @cache
    def solve(mask):
        if not mask:
            return 0, 0
        bit = mask & -mask
        skip, a = solve(mask ^ bit)
        take, b = solve((mask ^ bit) & ~adj[bit.bit_length() - 1])
        take += 1
        b |= bit
        if skip == take:
            return skip, a & b
        return (skip, a) if skip > take else (take, b)

    size, intersection = solve(sum(1 << i for i in rest))
    assert size == sum(tuple(sorted((x, y, i))) in faces for i in rest)
    return intersection


def inspect(n, faces):
    counts = Counter(sum(e in faces for e in combinations(q, 3))
                     for q in combinations(range(n), 4))
    assert counts[4] == 0
    core = {(x, y): forced(n, faces, x, y) for x, y in combinations(range(n), 2)}
    for a, b, c in faces:
        votes = ((core[a, b] >> c) & 1, (core[a, c] >> b) & 1, (core[b, c] >> a) & 1)
        assert sum(votes) >= 2
    return counts[3], counts[1]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    data = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE
    total = 0
    for n in range(3, 14):
        rows = [inspect(n, faces) for faces in graphs(n, data)]
        odd = {three + one for three, one in rows}
        assert len(odd) == 1
        print(f'n={n:2}  graphs={len(rows):3}  faces={FACES[n-3]:3}  odd={odd.pop():3}')
        if n == 12:
            print('  (three, one) by row:', rows)
        total += len(rows)
    print('PASS: parity by order and the two-forced-pairs condition on', total, 'graphs')
