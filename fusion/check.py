import json,sys,time
from fractions import Fraction as F
from itertools import permutations, combinations
from functools import lru_cache
from decimal import Decimal,getcontext
import audit as a
from pathlib import Path
if not __debug__:raise RuntimeError('enable assertions')
getcontext().prec=60
base=Path(sys.argv[1])
data=json.load(open(base/'cert.json'))
t=10**11
V8=range(8)
E8=tuple((i,j,k) for k in V8 for i,j in combinations(range(k),2))
def load(q):
    R={}
    for k,M,Z in data[str(q)]:
        if q==6:k=tuple(k)
        if q!=6:M={int(s):int(j)for s,j in M.items()}
        else:M={a_keys[k][j]:i for i,j in enumerate(M)}
        assert Z and all(len(v)==len(Z[0])for v in Z)
        assert k not in R
        R[k]={}
        for s,j in M.items():
            assert 0<=j<len(Z[0])
            R[k][s]=tuple(row[j]for row in Z)
    return R
a_keys={}
for line in open('keys.txt'):
    q,h,*ids=map(int,line.split())
    a_keys[q,h]=ids
H={i:load(i)for i in (6,7,8)}
sta={int(k):int(x)for k,x in data['sta'].items()}
assert min(sta.values())>=0
@lru_cache(None)
def dot(level,root,i,j):
    v=H[level].get(root,{})
    if i not in v or j not in v:return 0
    return sum(x*y for x,y in zip(v[i],v[j],strict=True))
def maxsq(level):
    return max([0]+[dot(level,k,i,i)for k in H[level]for i in H[level][k]])
masks=a.masks()
print('computing six scores',flush=True)
Z6={g:sum(n*dot(6,h,i,j) for (h,i,j),n in a.comp(g)[1].items()) for g in masks}
# oriented six-point orbits with a distinguished position
labels={}
P=[(p,tuple(a.ind[tuple(p[j] for j in row)]for row in a.E)) for p in permutations(range(6))]
@lru_cache(None)
def rooted(m):
    h=a.seen[m]
    if h not in labels:
        u=[1<<20]*6
        for p,I in P:
            val=a.proj(h,I);u[p[0]]=min(u[p[0]],val)
        labels[h]=u
    assert min(labels[h])==h
    for p,I in P:
        if a.proj(h,I)==m:return [labels[h][i]for i in p]
    raise ValueError(m)
def seven(g):
    s=[a.proj(g,p)for p in a.J]
    ids=[a.seen[v] for v in s]
    assert min(ids)>=0
    # Z7 is 7 * (mean Z6 + 8*sum of 7-pos pair terms twice)
    z=sum(Z6[h]for h in ids)
    for i,j in combinations(range(7),2):
        h=a.typ(s[i],j-1)[0]
        z+=112*dot(7,h,ids[i],ids[j])
    return z
R=[int(l.split()[1])for l in open('joint.tsv')]
Z7=[seven(g) for g in R]
print('computing eight scores',flush=True)
pairs=[]
for x,y in combinations(V8,2):
    r=[i for i in V8 if i not in (x,y)]
    pairs.append((x,y,[i for i,T in enumerate(E8)if x not in T and y not in T],[E8.index(tuple(sorted((x,y,i))))for i in r]))
M=56*t*t
def eight(g,z):
    u=sum(Z7[i]for i in z);v=0
    for x,y,I,B in pairs:
        s=a.proj(g,I)
        used.add(s)
        u+=112*dot(8,a.seen[s],z[x],z[y])
        for k,i in zip(rooted(s),B,strict=True):
            y=56*t*sta.get(k,0)
            u+=(g>>i&1)*y
            v+=y
    return (u,v)
used=set()
score=[]
for l in open('tight.txt'):
    g,*z=map(int,l.split())
    assert len(z)==8 and all(0<=i<len(R) for i in z)
    score.append(eight(g,z))
assert len(score)==5075
from residue import prep
import global_check as gc
L=prep()
C=F(471,1000)
S=gc.S
U=gc.U
sets=[list(map(int,l.split()[1:]))for l in open('tight.txt')]
ratios=[F(1000*M*sum(L[i][0]for i in z)+471*S*u,1000*M*sum(L[i][1]for i in z)+471*S*v) for (u,v),z in zip(score,sets,strict=True)]
if len(sys.argv)>2 and sys.argv[2]=="project":
    from project import compare
    compare(L,score,ratios)
    sys.exit()
q=max(ratios)
from obstruction import analyze
analyze(L,M,sets,score,S,q)
print("max row",ratios.index(q),"strict above 5/9",sum(a>F(5,9)for a in ratios),"ties",ratios.count(q))
def dec(v):return Decimal(v.numerator)/v.denominator
print('inside target',q,dec(q),'improvement',dec(U-q),flush=True)
assert q>F(557459,10**6)
assert 248*(q-F(5,9))-F(105,10**6)-F(1,1000)>C
charge=[int(((b*q-a)*10**9)//(C*S)) for a,b in L]
b=None
assert not H[7] and set(Z6)==set(masks)

with open(base/'values.txt','w')as f:
    print(q.numerator,q.denominator,file=f)
    print(len(used),file=f)
    for m in sorted(used):
        print(m,a.seen[m],Z6[a.seen[m]],*[sta.get(k,0) for k in rooted(m)],file=f)
    print(sum(len(v)for v in H[8].values()),file=f)
    for h,mp in H[8].items():
        for k,v in mp.items():print(4096*h+k,*v,file=f)
from price import price
d=price(base,a,R,H,sta,t,Z6,Z7,rooted,dot,maxsq,b,charge)
print('exterior per exception',float(d))
assert d<=F(173,100)
assert q==F(6053530130996449121662107919173531119,10859130661642128402938056554572409752)
print('global',q,dec(q),'gap',dec(q-F(5,9)))
