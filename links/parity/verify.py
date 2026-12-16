from itertools import combinations,permutations,product
from collections import Counter
if not __debug__:raise RuntimeError("enable assertions")
I=range(3)
G=list(product(I,repeat=2))
def legal(T):
    return all({x[k]for x in T}==set(I) and max(Counter(x[k]for x in T).values())<=2 for k in (0,1))
P=[set(t)for n in (4,6)for t in combinations(G,n) if legal(t)]
def admissible(X):
    return set.union(*X)==set(G) and not set.intersection(*X) and all(
        sum(p[k]==i for x in X for p in x)%2==0 for k in (0,1)for i in I)
A=[t for t in product(P,repeat=3)if admissible(t)]
heavy=[t for t in A if sum(map(len,t))>14]
factorizations=Counter(tuple(sorted(tuple(sorted(set(G)-u))for u in t))for t in heavy)
assert len(A)==1812 and len(heavy)==12 and sorted(factorizations.values())==[6,6]
print("even tables",Counter(sum(map(len,t))for t in A))
print("Latin factorizations",len(factorizations))
def compatible(U,V):
    for i,j in G:
        for b,c in product(I,repeat=2):
            if (i,j)in U[b] and (i,j)in V[c] and (-b-c)%3 not in [i,j]:return False
    return True
B=[t for t in A if all(sum((i,i) in x for x in t)==1 for i in I)]
assert len(B)==492
assert not any(compatible(U,V) for U,V in product(B,repeat=2))
print('diagonal-filtered tables',len(B),'compatible pairs',0)
# Four different rows can still have all four tensors Latin.
maps=[lambda x,y:x, lambda x,y:y, lambda x,y:(x+y)%3,lambda x,y:(x-y)%3]
miss={T:{tuple(maps[i](*p) for i in T) for p in G}for T in combinations(range(4),3)}
for M in miss.values():
    assert len(M)==9 and all(len({tuple(t[i]for i in s)for t in M})==9 for s in combinations(I,2))
assert all(any(tuple(v[i] for i in t) in miss[t] for t in miss)for v in product(I,repeat=4))
print('four-row example checked')
