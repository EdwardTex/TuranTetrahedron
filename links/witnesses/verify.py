from itertools import permutations,combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import defaultdict,Counter
from pathlib import Path
if not __debug__:raise RuntimeError("enable assertions")
V=tuple(range(6))
E=tuple((i,j,k)for k in V for i,j in combinations(range(k),2))
ind={p:i for i,r in enumerate(E)for p in permutations(r)}
def masks():
    forbidden=[sum(1<<ind[t]for t in combinations(c,3))for c in combinations(V,4)]
    perm=[tuple(ind[tuple(p[i]for i in t)]for t in E)for p in permutations(V)]
    seen=bytearray(1<<20)
    rows=[]
    for m in range(1<<20):
        if seen[m] or any(m&x==x for x in forbidden):continue
        rows.append(m)
        ones=[i for i in range(20)if m>>i&1]
        for p in perm:seen[sum(1<<p[i]for i in ones)]=1
    print('representatives',len(rows),'labelled',sum(seen))
    assert len(rows)==964 and [x for x in rows if x.bit_count()>=14]==[261091]
    return rows
@lru_cache(None)
def splits(v):
    k=len(v)//2
    return [(p,tuple(i for i in z if i not in p))for z in combinations(v,2*k) for p in combinations(z,k) if z[0]==p[0]]
@lru_cache(None)
def indices(t):
    return [ind[r]for r in combinations(t,3)]
def comp(m):
    @lru_cache(None)
    def code(t):
        v=0
        for k in indices(t):v=v*2+((m>>k)&1)
        return v
    rows=Counter()
    for r in range(5):
        for h in combinations(V,r):
            a=min(code(p)for p in permutations(h))
            for t in permutations(h):
                if code(t)!=a:continue
                def ext(u):return min(code(t+p)for p in permutations(u))
                for u,v in splits(tuple(i for i in V if i not in h)):
                    i,j=sorted((ext(u),ext(v)))
                    rows[(r,a),i,j]+=2
    lin=0
    for h in combinations(V,4):
        a,b=sorted(set(V)-set(h))
        for x in h:
            u=min(code((x,)+p) for p in permutations(sorted(set(h)-{x})))
            assert u in [0,1,2,3,6,7,14]
            lin+=weights[[0,1,2,3,6,7,14].index(u)]*(9*code((x,a,b))-5)
    return lin,rows

def verify(tag,mult,price,kappa):
    global weights
    with open(tag+'.txt') as f:
        s=int(f.readline())
        k,*weights=map(int,f.readline().split())
        assert s==10**12 and len(weights)==k==7 and min(weights)>=0
        data={m:comp(m) for m in masks()}
        keys=defaultdict(set)
        for _,C in data.values():
            for k,i,j in C:keys[k].update([i,j])
        assert Path('../circuit/keys.txt').read_text()==''.join(' '.join(map(str,(*k,*sorted(v))))+'\n'for k,v in sorted(keys.items()))
        vectors={}
        for k,v in sorted(keys.items()):
            l,*A=map(int,f.readline().split())
            assert l==len(A)==len(v)**2
            vectors[k]={i:A[j::len(v)]for j,i in enumerate(sorted(v))}
        assert not f.read().strip()
    @lru_cache(None)
    def dot(k,i,j):return sum(a*b for a,b in zip(vectors[k][i],vectors[k][j],strict=True))
    top=F(-10)
    for m,(lin,C) in data.items():
        z=sum(c*dot(*key)for key,c in C.items())
        n=m.bit_count()
        def face(*p):return (m>>ind[p])&1
        t=d=g=0
        for Y in combinations(V,3):
            W=[x for x in V if x not in Y and all(face(x,*p) for p in combinations(Y,2))]
            t+=len(W)
            for x,y in combinations(W,2):
                c=sum(face(x,y,z)for z in Y)
                assert c<=1
                d+=1-c
                g+=c
        assert g==sum(sum(face(*p)for p in combinations(U,3))==7 for U in combinations(V,5))
        value=F(g,6) if kappa==0 else F(t-kappa*d,60)
        y=F(n,20)-F(mult,10**6)*value+F(lin,s)+F(z,s*s)
        if y>top:top=y;winner=m
    print(tag,'upper',top,'at',winner)
    bound=F(price,10**6)
    assert top<=bound
    limit=(F(5,9)-bound)/F(mult,10**6)
    print('lower',limit,float(limit))
    if kappa==0:assert limit>F(33,100)
    if kappa==3:assert limit-F(1,27)>F(1,15)
    if kappa==6:assert 6*limit*F(13,25)**2>F(1,9)
if __name__=='__main__':
    verify('seven',695956,325382,0)
    verify('pairs',5051277,29675,3)
    verify('ratio',2518925,380902,6)
