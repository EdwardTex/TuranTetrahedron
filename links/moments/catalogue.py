"""Encode the catalogue with short simultaneous equality directions."""
from itertools import combinations
from pathlib import Path
import sys


def witness(n, links):
    v = range(n)
    k = n // 3
    d = [[sum(j in s for s in links[i]) for j in v] for i in v]
    a = [[len(links[i] & links[j]) for j in v] for i in v]
    for width in (1, 2):
        for p in combinations(v, width):
            for q in combinations([i for i in v if i not in p], width):
                x = [int(i in p)-int(i in q) for i in v]
                if all(sum(m[i][j]*x[j] for j in v) == t*x[i]
                       for m, t in ((d, -k), (a, k)) for i in v):
                    return x
    raise ValueError('no short witness')


out = []
for n, m, e in zip(range(3, 14), [1,1,1,1,4,6,2,20,40,4,138],
                   [1,3,7,14,23,36,54,75,102,136,174]):
    data = (Path(sys.argv[1])/f'{n}.dat').read_text().splitlines()
    assert len(data) == m
    widths = []
    for row in data:
        H = {frozenset(int(i, 16) for i in s) for s in row.split()}
        assert len(H) == e and all(len(s) == 3 and max(s) < n for s in H)
        links = [{s - {i} for s in H if i in s} for i in range(n)]
        labels = [sum(1 << (n*i+j) for pair in r for i in pair
                      for j in pair if i != j) for r in links]
        x = witness(n, links)
        widths.append(sum(map(abs, x)))
        out.append(f'({n}, #{labels}, #{x})')
    print('order, graphs, 2-point witnesses, 4-point witnesses:', n, m,
          widths.count(2), widths.count(4))
Path(sys.argv[2]).write_text('import Catalogue\nopen Catalogue\nset_option maxHeartbeats 4000000\n' +
    'def xs : List (Nat × Array Nat × Array Int) := [\n' +
    ',\n'.join(out) + ']\ntheorem checkCatalogue : batch xs = true := by native_decide\n' +
    '#print axioms checkCatalogue\n')
