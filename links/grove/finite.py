"""Minimum number of missing pairs in a triangle cover at a minimum-codegree endpoint."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
assert __debug__

def best(n,row,x):
    V=range(n)
    def edge(i,j):
        return row>>(i*n+j)&1
    tri=[sum(1<<v for v in t) for t in combinations(V,3)
         if all(edge(i,j) for i,j in combinations(t,2))]
    @lru_cache(None)
    def cost(c):
        for t in tri:
            if not c&t:
                return min(cost(c|1<<v) for v in V if t>>v&1)
        return sum(1-edge(i,j) for i,j in combinations([a for a in V if c>>a&1],2)),c
    b,c=cost(0)
    assert not c>>x&1
    return b,c

def main(base,L,out):
    print('import Catalogue\nopen Grove\nset_option maxRecDepth 5000\nset_option maxHeartbeats 8000000',file=L)
    print('n index minimum root other cover_mask missing',file=out)
    count=Counter()
    for n,size,m in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138],[1,3,7,14,23,36,54,75,102,136,174]):
        graphs=(base/f'{n}.dat').read_text().splitlines()
        assert len(graphs)==size
        for idx,line in enumerate(graphs):
            V=range(n)
            H={tuple(sorted(int(i,16) for i in t)) for t in line.split()}
            assert len(H)==m and H<=set(combinations(V,3))
            assert all(any(t not in H for t in combinations(u,3)) for u in combinations(V,4))
            rows=[0]*n
            d=[[0]*n for _ in V]
            for t in H:
                for i in t:
                    j,k=sorted(set(t)-{i})
                    rows[i]|=(1<<(n*j+k))|(1<<(n*k+j))
                    d[i][j]+=1
                    d[i][k]+=1
            r=min(d[i][j] for i,j in combinations(V,2))
            b,c,x,y=min((*best(n,rows[i],i),i,d[i].index(r)) for i in V if r in d[i])
            assert b<=1 and d[x][y]==r
            count[n,b]+=1
            print(n,idx,r,x,y,c,b,file=out)
            print(f'theorem case_{n}_{idx} : check {n} #{rows} {x} {y} {r} {c} = true := by decide +kernel', file=L)
    print('#print axioms case_13_137',file=L)
    for n in range(3,14):print(n,count[n,0],count[n,1])
    assert sum(count.values())==218
    print('Pass on 218, exactly one missing pair needed:',sum(count[n,1] for n in range(3,14)))

if __name__=='__main__':
    with open(sys.argv[2],'w') as L, open(sys.argv[3],'w') as out:
        main(Path(sys.argv[1]),L,out)
