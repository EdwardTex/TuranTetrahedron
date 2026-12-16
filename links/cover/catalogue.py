"""Compute alpha and the minimum vertex cover of the link triangles separately."""
from itertools import combinations, permutations
from pathlib import Path
from collections import Counter

def mask(s):
    return sum(1 << y for y in s)

def first_cover(V,sets):
    for r in range(len(V)+1):
        for t in combinations(V,r):
            a = mask(t)
            if all(a&b for b in sets):
                return a

def compute(n,line):
    H = set()
    for t in line.split():
        H.update(permutations(int(i,16) for i in t))
    A,B,G = [],[],[]
    for x in range(n):
        V = [y for y in range(n) if y!=x]
        E = [mask((y,z)) for y,z in combinations(V,2) if (x,y,z) in H]
        T = [mask(t) for t in combinations(V,3)
             if all((x,y,z) in H for y,z in combinations(t,2))]
        A.append(mask(V)^first_cover(V,E))
        B.append(first_cover(V,T))
        G.append(mask(n*y+z for u,y,z in H if u==x))
    return A,B,G

if __name__ == '__main__':
    count = failures = 0
    with open('Witness.lean','w') as out, open('choices.txt','w') as cert:
        print('import Catalogue\nopen LinkCover\nset_option maxHeartbeats 10000000',file=out)
        for n in range(3,14):
            g = []
            counts = Counter()
            for i,line in enumerate(Path(f'{n}.dat').read_text().splitlines()):
                a,b,h = compute(n,line)
                gaps = [x.bit_count()-y.bit_count() for x,y in zip(a,b)]
                assert sum(gaps)>0
                g.append(sum(gaps))
                counts[min(gaps)]+=1
                count += 1
                failures += min(gaps)<0
                print(n,i,*a,*b,file=cert)
                print(f'theorem case_{n}_{i} : check {n} {a} {b} {h} = true := by decide +kernel',file=out)
            print(n,len(g),min(g),max(g),sorted(counts.items()),flush=True)
        print('#print axioms case_13_137',file=out)
    assert count==218 and failures==26
