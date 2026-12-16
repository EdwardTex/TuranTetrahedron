"""Enumerate labelled link slices. Generate an independent Lean bitset check."""
from itertools import permutations, combinations
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'echo'))
from prices import read


def orbits(n):
    pairs = list(combinations(range(n), 2))
    left = set(range(1 << len(pairs)))
    result = {}
    while left:
        m = min(left)
        edges = [e for k,e in enumerate(pairs) if m>>k & 1]
        images = {sum(1 << pairs.index(tuple(sorted((p[i],p[j]))))
                      for i,j in edges) for p in permutations(range(n))}
        result.update({e:m for e in images})
        left -= images
    return result


def catalogue(path, output):
    reps = {size:orbits(size) for size in (4,5)}
    seen = {size:{} for size in reps}
    rows = roots = 0
    out = Path(output)
    with (out/'Witness.lean').open('w') as log:
        print('import Catalogue\nopen Pentagon\nset_option maxHeartbeats 12000000',file=log)
        for n,index,h in read(path):
            masks = []
            for x in range(n):
                edges = {tuple(a for a in e if a!=x) for e in h if x in e}
                masks.append(sum((1<<(n*i+j))+(1<<(n*j+i)) for i,j in edges))
                for size,table in reps.items():
                    for leaves in combinations([i for i in range(n) if i!=x],size):
                        m = sum(1<<k for k,e in enumerate(combinations(leaves,2)) if e in edges)
                        seen[size].setdefault(table[m], (n,index,x,*leaves))
                roots += 1
            rows += 1
            print(f'theorem test_{n}_{index} : check {n} {masks} = true := by decide +kernel',file=log)
        print('#print axioms test_13_137',file=log)
    assert rows==218
    with (out/'examples.txt').open('w') as f:
        print('size orbit_minimum n graph root leaves',file=f)
        for size,table in reps.items():
            absent = sorted(set(table.values())-seen[size].keys())
            print('graphs',rows,'links',roots,'size',size,'observed',len(seen[size]),'absent',absent)
            assert (len(seen[size]),absent) == {4:(11,[]),5:(33,[220])}[size]
            for m,entry in sorted(seen[size].items()):
                print(size,m,*entry,file=f)
    assert sorted(sum(1 for k,e in enumerate(combinations(range(5),2)) if 220>>k&1 and v in e)
                  for v in range(5)) == [2]*5


if __name__ == '__main__':
    catalogue(*sys.argv[1:])
