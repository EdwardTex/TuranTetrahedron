from check import *
from collections import Counter
L=[]
for u in combinations(V,2):
 for v in combinations([x for x in V if x not in u],2):
  L.append((u,v,tuple(x for x in V if x not in u+v)))
pairs=list(combinations(V,2))
W=[tuple(pairs.index(a)for a in u)for u in L]
F=[[[sum(face(*e) for e in product(a,b,c))for c in pairs]for b in pairs]for a in pairs]
def value(p,q,r):
 return F[p[0]][q[1]][r[1]]+F[p[1]][q[2]][r[2]]
def sym(p,q,r):
 return value(p,q,r)+value(q,r,p)+value(r,p,q)
from itertools import combinations_with_replacement as cr
c=Counter(sym(*t)for t in cr(W,3))
print(len(L), c.total(),min(c),c[min(c)],min(sym(p,p,p)for p in W))
assert len(W)==90 and len(set(W))==90
assert min(c)==6 and min(sym(p,p,p)for p in W)==6
assert c.total()==125580
