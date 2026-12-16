"""Verify on all triples, then emit independent Lean checks from the input graphs."""
from itertools import combinations, permutations
from pathlib import Path
from collections import Counter

graphs = {n:Path(f'{n}.dat').read_text().splitlines() for n in range(3,14)}
ids = [(n,i) for n in graphs for i in range(len(graphs[n]))]
rows = [list(map(int,L.split())) for L in Path('core.txt').read_text().splitlines()]
assert len(ids)==218 and ids==[(r[0],r[1]) for r in rows]
counts = Counter()
with open('Witness.lean','w') as f:
    print('import Core\nopen CoreFDF\nset_option maxHeartbeats 8000000',file=f)
    for n,i,b,*o in rows:
        assert len(o)==n and 0<=b<2**n and b.bit_count()<=1
        counts[n,bool(b)]+=1
        V = range(n)
        W = {x for x in V if not b>>x&1}
        H = set()
        for t in graphs[n][i].split():
            H.update(permutations(int(x,16) for x in t))
        O = [{y for y in V if r>>y&1} for r in o]
        for x in W:
            I = {y for y in W if x in O[y]}
            assert O[x]<=W-{x} and not I&O[x] and len(W-{x}-I-O[x])<=len(O[x])
        for t in combinations(W,3):
            allowed = all(len(O[x].intersection(t))<2 and
                          any(y in O[x] or x in O[y] for y in t) for x in t)
            assert allowed == (t in H)
        G = [sum(1<<(n*y+z) for a,y,z in H if x==a) for x in V]
        print(f'theorem case_{n}_{i} : check {n} {b} {o} {G} = true := by decide +kernel',file=f)
    print('#print axioms case_13_137',file=f)
print('order, full, delete one:',[(n,counts[n,False],counts[n,True])for n in graphs])
assert sum(v for (n,b),v in counts.items() if b)==37
