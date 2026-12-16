from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

def check(base,orient):
    total=0
    cases=[]
    for n,size,m in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138],[1,3,7,14,23,36,54,75,102,136,174]):
        rows=(base/f"{n}.dat").read_text().splitlines()
        assert len(rows)==size
        C=Counter()
        for j,row in enumerate(rows):
            H={p for t in row.split() for p in permutations(int(x,16) for x in t)}
            assert len(H)==6*m
            V=range(n)
            a,b,k,*masks=map(int,next(orient).split())
            assert (a,b,k)==(n,j,int(n%3!=0)) and len(masks)==n
            O=[{x for x in V if z>>x&1}for z in masks]
            assert all(0<=z<1<<n for z in masks)
            I=[{y for y in V if x in O[y]} for x in V]
            M=[set(V)-I[x]-O[x]-{x} for x in V]
            mixed=False
            for x in V:
                assert x not in O[x] and not O[x]&I[x]
                assert not any((x,y,z) in H for y,z in combinations(O[x],2))
                assert n//3<=len(O[x])<=(n+2)//3
                assert n-k<=2*len(O[x])+len(I[x])<=n
                mixed |= any((x,u,y) in H and (x,u,z) in H and (x,y,z) in H
                         for u in O[x] for y,z in combinations(M[x],2))
                assert not any(all((x,y,z) not in H for y,z in combinations(S,2))
                    for S in combinations(set(V)-{x},len(O[x])+2))
            C[mixed]+=1
            total+=1
            graph=[sum(1<<(n*y+z) for u,y,z in H if u==x) for x in V]
            cases.append((n,masks,graph))
        print(n,size,C[True])
    assert total==218 and not list(orient)
    with Path(sys.argv[2]).open('w') as out:
        print('import Catalogue\nopen Inlet\nset_option maxRecDepth 6000\nset_option maxHeartbeats 26000000',file=out)
        for j,(n,O,H) in enumerate(cases):
            print(f'def b{j} := check {n} {O} {H}',file=out)
            print(f'theorem h{j} : b{j} = true := by decide +kernel',file=out)
        print('theorem allCases : ['+', '.join(f'b{i}' for i in range(total))+'].all id = true := by',file=out)
        print('  simp only ['+', '.join(f'h{i}' for i in range(total))+']',file=out)
        print('  rfl\n#print axioms allCases',file=out)
if __name__=='__main__':
    with open(Path(__file__).with_name("rows.txt")) as file:check(Path(sys.argv[1]),file)
