from itertools import permutations,combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import defaultdict,Counter
from math import isqrt
import sys
if not __debug__:raise RuntimeError("enable assertions")
V=tuple(range(6))
E=tuple((i,j,k)for k in V for i,j in combinations(range(k),2))
ind={p:i for i,r in enumerate(E)for p in permutations(r)}
def masks():
    forbidden=[sum(1<<ind[t]for t in combinations(c,3))for c in combinations(V,4)]
    perm=[tuple(ind[tuple(p[i]for i in t)]for t in E)for p in permutations(V)]
    global seen
    seen=[-1]*(1<<20)
    rows=[]
    for m in range(1<<20):
        if seen[m]>=0 or any(m&x==x for x in forbidden):continue
        rows.append(m)
        ones=[i for i in range(20)if m>>i&1]
        for p in perm:seen[sum(1<<p[i]for i in ones)]=m
    print('representatives',len(rows),'labelled',sum(x>=0 for x in seen))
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
    b=sum(code(t).bit_count()==7 for t in combinations(V,5))
    assert all(code(t).bit_count()<=7 for t in combinations(V,5))
    return b,rows
def vectors():
    vec={}
    with open('six.txt')as f:
        assert int(f.readline())==10**12
        assert list(map(int,f.readline().split()))==[7]+[0]*7
        for row in open('keys.txt'):
            t,h,*keys=map(int,row.split())
            n,*v=map(int,f.readline().split())
            assert n==len(v)==len(keys)**2
            vec[t,h]={k:v[j::len(keys)]for j,k in enumerate(keys)}
        assert not f.read().strip()
    return vec
def load():
    global selected,coef,w,feat
    feat={}
    with open('more.txt')as f:
        a,b,c,d=map(int,f.readline().split());coef=F(a,b);w=F(c,d)
        selected=set(map(int,f.readline().split()))
        assert 261091 in selected
        for _ in range(int(f.readline())):
            key,*codes=map(int,f.readline().split())
            codes.insert(0,-1)
            assert all(q//100 in selected for q in codes[1:])
            v=list(map(int,f.readline().split()))
            assert len(v)==len(codes)**2
            feat[key]={k:v[j::len(codes)]for j,k in enumerate(codes)}
        assert not f.read().strip()
@lru_cache(None)
def dot(t,h,i,j):
    if t==5:
        block=feat.get(h,{})
        if i not in block or j not in block:return 0
    else:block=vec[t,h]
    return sum(a*b for a,b in zip(block[i],block[j],strict=True))
D=420*10**24
def typ(m,p):
    deg=[0]*6
    for i,(a,b,c) in enumerate(E):
        if m>>i&1 and p not in (a,b,c):
            deg[a]+=1;deg[b]+=1;deg[c]+=1
    k=sum(10**j*t for j,t in enumerate(sorted(deg)[1:]))
    return k,m.bit_count()-sum(deg)//3
def six(m):
    z=sum(n*dot(*k,i,j)for (k,i,j),n in comp(m)[1].items())
    y=0
    for r in range(6):
        h,c=typ(m,r)
        y+=dot(5,h,-1,-1)+2*dot(5,h,-1,m*100+c)
    q=D*F(m.bit_count(),20)+420*z+70*y
    assert q.denominator==1
    return q.numerator
P=tuple(combinations(range(6),2))
E7=E+tuple((a,b,6)for a,b in P)
U=range(7)
J=tuple(tuple(k for k,r in enumerate(E7)if i not in r)for i in U)
def proj(m,id):return sum((m>>k&1)<<i for i,k in enumerate(id))
@lru_cache(None)
def pairmask(i,j):
    return sum(1<<k for k,r in enumerate(E7)if i not in r and j not in r)
def verify7(rows):
    reg=max(v for m,v in rows.items()if m not in selected)
    single=max(v for m,v in rows.items()if m in selected and m!=261091)
    top=7*reg
    count=Counter()
    for m in sorted(selected):
        tests=[sum(1<<P.index(t)for t in combinations(r,2))for i,r in enumerate(E)if m>>i&1]
        for u in range(1<<15):
            if any(u&k==k for k in tests):continue
            y=m+(u<<20)
            g=[proj(y,p)for p in J]
            z=[seen[k]for k in g]
            assert min(z)>=0
            S=[i for i,v in enumerate(z) if v in selected]
            n=z.count(261091)
            if len(S)<2 and not n:continue
            score=3 if n==3 else -1 if n==2 else 0
            p=sum(rows[t]for t in z)-int(7*D*w/3)*score
            assert n<=3
            count[n]+=1
            for i,j in combinations(S,2):
                h,a=typ(g[i],j-1)
                b=typ(g[j],i)
                assert h==b[0]
                p+=140*dot(5,h,100*z[i]+a,100*z[j]+b[1])
            if p>top:top=p
    print('checked',count,'regular',float(F(reg,D)),'one',float(F(6*reg+single,7*D)))
    top=max(top,6*reg+single)
    print('upper',F(top,7*D),top/(7*D),'gap',float(F(5,9)-F(top,7*D)))
    return top
if __name__=='__main__':
    L=masks()
    vec=vectors()
    load()
    assert coef==0 and w>0 and (7*D*w/3).denominator==1
    rows={m:six(m)for m in L}
    print('six complete',coef,w,flush=True)
    result=verify7(rows)
    limit,a,b=map(int,open("target.txt").read().split())
    assert coef==F(a,100) and w==F(b,100)
    assert 10**6*result<=limit*7*D and limit==556763 and a==0 and b==20
