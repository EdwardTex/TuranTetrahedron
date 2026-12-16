from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')

def pack(rows):
    return max((1+pack([b for b in rows[t+1:] if set(a).isdisjoint(b)])
                for t,a in enumerate(rows)),default=0)

def run(base,output):
    cases=[]
    for n,size,m in zip(range(4,14),[1,1,1,4,6,2,20,40,4,138],[3,7,14,23,36,54,75,102,136,174]):
        lines=(base/f'{n}.dat').read_text().splitlines()
        assert len(lines)==size
        V=range(n)
        sizes=Counter()
        counts=[]
        for line in lines:
            H={tuple(sorted(int(x,16)for x in t))for t in line.split()}
            assert len(H)==m
            N=[[set()for _ in V]for _ in V]
            for e in H:
                for i,j,x in permutations(e):N[i][j].add(x)
            assert max(len(S)for L in N for S in L)==(2*n-1)//3
            good=[]
            for r in sorted(H):
                U=sorted(set(V)-set(r))
                d=[sum(len(N[i][x])for i in r)for x in U]
                if max(d)-min(d)>1:continue
                if not all(1<=sum(y in N[i][x] for i in r)<=2 for x,y in combinations(U,2)):continue
                good.append(r)
                choices=[(i,j,k,x)for i,j,k in permutations(r)if i<j for x in U if not N[i][x]&N[j][x]]
                assert choices
                if len(good)==1:
                    masks=[sum(1<<(n*y+z)for y in V for z in N[x][y])for x in V]
                    cases.append((n,*choices[0],min(d),masks))
            assert good
            counts.append(len(good))
            sizes[pack(good)]+=1
        print('n, classes, min/max qualifying faces, disjoint packing counts',n,size,min(counts),max(counts),dict(sorted(sizes.items())))
    assert len(cases)==217
    with output.open('w')as out:
        print('import Catalogue\nopen Lagoon\nset_option maxRecDepth 6000\nset_option maxHeartbeats 26000000',file=out)
        for t,(*nums,H)in enumerate(cases):
            print(f'def b{t} := check',*nums,H,file=out)
        print('theorem allCases : ['+', '.join(f'b{i}'for i in range(217))+'].all id = true := by native_decide',file=out)
        print('#print axioms allCases',file=out)

if __name__=='__main__':
    run(Path(sys.argv[1]),Path(sys.argv[2]))
