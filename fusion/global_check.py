from flags import *
from collections import defaultdict
if not __debug__:raise RuntimeError('enable assertions')
Q=F(12131078480536523811484838893296917069,21761341827791045975175491057073268285)
W=dict(tuple(map(int,line.split()))for line in open('weights.txt'))
assert len(W)==63
peak=max(map(abs,W.values()))
D=defaultdict(list)
for line in open('squares.txt'):
 k,w,*data=map(int,line.split())
 assert w>=0 and len(data)%2==0
 D[k].append((w,dict(zip(data[::2],data[1::2]))))
bound=21*max(sum(w*max(map(abs,f.values()))**2 for w,f in v)for v in D.values())
print('weights',peak,'squares',sum(map(len,D.values())),'bound',bound)
@lru_cache(None)
def prod(h,u,v):
 return sum(w*f.get(u,0)*f.get(v,0)for w,f in D[h])
P2=list(combinations(range(5),2))
P5=[([C.index(tuple(sorted(t)))for t in combinations(p,3)],[P2.index(tuple(sorted(t)))for t in combinations(p,2)])for p in permutations(range(5))]
@lru_cache(None)
def perm(m):
 v=min(bits(m,a)for a,b in P5)
 return v,[b for a,b in P5 if bits(m,a)==v]
@lru_cache(None)
def can(m,u):
 return min(bits(u,p)for p in perm(m)[1])
Z=[]
for i,j in combinations(V,2):
 v=sorted(set(V)-{i,j})
 Z.append((mask(v),*[ [ind[tuple(sorted((a,b,k)))]for a,b in combinations(v,2)] for k in (i,j)]))
ans=[]
for line,(i,a,b,A,B)in zip(open('joint.tsv'),rows(),strict=True):
 ii,m,_,_=map(int,line.split())
 assert i==ii and 9*a>5*b
 a+=sum(W[k]*A[k]for k in B)
 b+=sum(W[k]*B[k]for k in B)
 for g,y,z in Z:
    h=bits(m,g)
    a+=prod(perm(h)[0],can(h,bits(m,y)),can(h,bits(m,z)))
 assert b>0
 ans.append((F(a,b),i))
U,hit=max(ans)
print('exact',U,hit)
getcontext().prec=50
for name,q in [('upper',U),('drop',Q-U),('gap',U-F(5,9))]:print(name,Decimal(q.numerator)/q.denominator)
assert len(ans)==len(set(i for x,i in ans))==3089 and U<Q
assert 248*S>105*peak
assert 248*S*(U-F(5,9))-105*peak-bound>=F(3,4000)*(627*S+105*peak)
if __name__=='__main__':
 assert (U.numerator,U.denominator,hit)==tuple(map(int,open('target.txt').read().split()))
