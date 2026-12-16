"""Independent check by enumerating legal ordered word rules."""
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from pathlib import Path
import sys
if not __debug__: raise RuntimeError("enable assertions")
C=range(3)
pairs=list(permutations(C,2))
rain=list(permutations(C))
def pairs_ok(i,j):
    vv=[w for w in product((i,j),repeat=3) if len(set(w))==2]
    subsets=[set(combinations(w,3)) for w in product((i,j),repeat=4)]
    return [{w for w,b in zip(vv,bits) if b} for bits in product([0,1],repeat=6)
            if all(not s.issubset({w for w,b in zip(vv,bits) if b})for s in subsets)]

def coefficients():
    cand=[pairs_ok(i,j) for i,j in combinations(C,2)]
    assert [len(x) for x in cand]==[32]*3
    forbidden=[set(combinations(w,3))for w in product(C,repeat=4) if len(set(w))==3]
    cross=[set(r)for k in range(7)for r in combinations(rain,k)]
    sets=set()
    for a,b,c in product(*cand):
        same=a|b|c
        counts=tuple(len(same&set(permutations((i,i,j))))for i,j in pairs)
        for v in reversed(cross):
            if not any(t<=same|v for t in forbidden):
                sets.add(counts+(len(v),))
                break
    # Keep undominated upper bounds, all coefficients of H are nonnegative.
    best=[]
    for v in sorted(sets,key=sum,reverse=True):
        if not any(all(i<=j for i,j in zip(v,u))for u in best):best.append(v)
    return sorted(best)

def cells():
    for a in C:
        for b in range(3-a):
            c=3-a-b
            x=(a,b,c);y=(a+1,b,c-1);z=(a,b+1,c-1)
            yield x,y,z
            if c>1:yield y,z,(a+1,b+1,c-2)

def coef(t):
    ans=[sum(x[i]*y[i]*z[j] for x,y,z in permutations(t))for i,j in pairs]
    return tuple(ans+[sum(x[0]*y[1]*z[2]for x,y,z in permutations(t))])

def canonical(v):
    return min(tuple(v[pairs.index((s[i],s[j]))]for i,j in pairs)+(v[-1],)for s in rain)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def grid():
    best=coefficients()
    assert len(best)==171
    all_tests=[t for f in cells()for t in combinations_with_replacement(f,3)]
    assert len(all_tests)==90
    tests={coef(t)for t in all_tests}
    reduced={canonical(v)for v in tests if not any(v!=u and all(i<=j for i,j in zip(v,u))for u in tests)}
    assert [max(dot(v,p)for p in best)for v in sorted(reduced)]==[84,88,86,89,90,90]
    assert max(dot(v,p)for v in tests for p in best)==90
    assert all(max(dot(coef(t),p)for p in best)<90 for t in all_tests if t[0]==t[1]==t[2]!=(1,1,1))
    print('maximal vectors, tests, distinct, reduced:',len(best),len(all_tests),len(tests),len(reduced))
    for v in sorted(reduced):print(v,max(dot(v,p)for p in best))

def packing(rows,m):
    if m==0:return 0
    best=0
    for j,a in enumerate(rows):
        best=max(best,1+packing([b for b in rows[j+1:]if set(a).isdisjoint(b)],m-1))
        if best==m:break
    return best
def catalogue(folder):
    for n,total,e in zip(range(4,14),[1,1,1,4,6,2,20,40,4,138],[3,7,14,23,36,54,75,102,136,174]):
        lines=(folder/f'{n}.dat').read_text().splitlines()
        assert len(lines)==total
        info=[]
        for t,line in enumerate(lines):
            V=range(n)
            H={tuple(sorted(int(i,16)for i in w))for w in line.split()}
            assert len(H)==e
            d=Counter(p for r in H for p in combinations(r,2))
            def spread(r):
                z=[sum(d[tuple(sorted((x,i)))]for i in r)for x in V if x not in r]
                return max(z)-min(z)
            G=[r for r in combinations(V,3)if spread(r)<=1]
            info.append((sum(x*x for x in d.values()),t,packing(G,n//3),packing([r for r in G if r in H],n//3)))
        b=max(info)
        assert sum(row[0]==b[0]for row in info)==1
        assert b[2]==b[3]==n//3
        # A smaller edge count cannot win even at the general square bound.
        excess=(2*n-3)*(e-1)-b[0]
        assert max(0,excess)**2<81*n**3
        print(n,'best (squares,index,packing,face packing)',b,'all packings',sorted(Counter(z[2]for z in info).items()))
if __name__=='__main__':
    grid()
    catalogue(Path(sys.argv[1]))
