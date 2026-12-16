"""Construct exact link witnesses and emit closed Lean checks for the catalogue."""
from itertools import combinations
from pathlib import Path
import sys
assert __debug__
def search(n,x,G):
    k=n//3
    V=set(range(n))-{x}
    R={i:V-G[i]-{i} for i in V}
    A=[set(a) for a in combinations(sorted(V),k)
       if all(j in R[i] for i,j in combinations(a,2))]
    ok=bad=None
    for a,b in combinations(A,2):
        if a&b or any(b-G[i] for i in a):continue
        S=a|b
        order=[]
        while S!=V:
            y=next((i for i in sorted(V-S) if len(R[i]&S)>=k-1),None)
            if y is None:break
            S.add(y)
            order.append(y)
        if S==V:
            if ok is None:ok=(a,b,order)
        elif bad is None:
            bad=(a,b,order,sorted(V-S))
    assert ok
    return ok,bad
def mask(a):return sum(1<<i for i in a)
def main(base,out):
    total=0
    first=True
    for n,size,m in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138],[1,3,7,14,23,36,54,75,102,136,174]):
        rows=(base/f'{n}.dat').read_text().splitlines()
        assert len(rows)==size
        stalled=graphs=0
        for j,row in enumerate(rows):
            H={tuple(sorted(int(x,16) for x in t)) for t in row.split()}
            assert len(H)==m and all(len(set(t))==3 and 0<=min(t)<=max(t)<n for t in H)
            assert all(any(t not in H for t in combinations(q,3)) for q in combinations(range(n),4))
            cases=[]
            failed=False
            for x in range(n):
                G=[set() for _ in range(n)]
                for t in H:
                    if x in t:
                        y,z=sorted(set(t)-{x})
                        G[y].add(z)
                        G[z].add(y)
                (a,b,order),bad=search(n,x,G)
                if bad:
                    if first:
                        print('First stalled choice',n,j,x,bad,'success',a,b,order)
                        first=False
                    failed=True
                    stalled+=1
                g=sum(mask(s)<<(i*n) for i,s in enumerate(G))
                cases.append(f'check {n} {x} {g} {mask(a)} {mask(b)} {order}')
                total+=1
            graphs+=failed
            print(f'theorem case_{n}_{j} : (', ' &&\n '.join(cases),') = true := by decide +kernel',file=out)
        print(n,size,n*size,graphs,stalled)
    print('Links:',total)
if __name__=='__main__':
    with open(sys.argv[2],'w') as out:
        print('import Catalogue\nopen Peel\nset_option maxRecDepth 5000\nset_option maxHeartbeats 15000000',file=out)
        main(Path(sys.argv[1]),out)
        print('#print axioms case_13_137',file=out)
