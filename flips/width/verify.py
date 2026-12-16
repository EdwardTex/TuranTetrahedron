"""Integer replay of the eleven-type bound, with no solver or graph library."""
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement as multi
from collections import Counter
from math import comb

row = [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
V = range(11)
def H(x,y,z):
    return row[(y-x)%11] >> ((z-x)%11) & 1

def opt(j):
    original = frozenset(x for x in V if H(0,j,x))
    edges = [(x,y) for x,y in multi(V,2) if H(0,x,y) and H(j,x,y)]
    assert sum(x==y for x,y in edges) + H(0,j,0)+H(0,j,j)<=3
    def ok(s):
        return all(x not in s or y not in s for x,y in edges)
    n = len(original)
    assert not any(ok(s) for s in combinations(V,n+1))
    others = [frozenset(s) for s in combinations(V,n) if ok(s) and set(s)!=original]
    assert ok(original)
    for s in others:
        assert (0 in s)+(j in s)-H(0,j,0)-H(0,j,j)==(2 if j==0 else 1)
    return [original]+others

options = list(map(opt,V))
def menu(x,y):
    return [frozenset((a+x)%11 for a in s) for s in options[(y-x)%11]]
def mask(s):
    return sum(1<<x for x in s)
print('Maximum sets, original first:', [list(map(mask,m))for m in options])
positive = set()
for j,k in product(V,repeat=2):
    assert set(menu(j,k))==set(menu(k,j))
    t = (0,j,k)
    menus = [menu(*t[:i],*t[i+1:]) for i in range(3)]
    for s in product(*menus):
        active = [i for i in range(3) if s[i]!=menus[i][0]]
        g = int(not (s[0]&s[1]&s[2]))+2*H(*t)-sum(v in S for v,S in zip(t,s))
        if j==k==0:
            assert g<=-comb(len(active),2)
        if g>0:
            assert g==1 and len(active)==1 and not H(*t)
            i, = active
            u,v,w = t[i],t[(i+1)%3],t[(i+2)%3]
            assert v==w and H(u,u,v)
            positive.add((mask([(a-v)%11 for a in s[i]]),(u-v)%11))
assert positive=={(21,10),(517,8),(641,6),(641,8)}
assert H(0,6,8) and len(menu(6,8))==1
print('Positive local cases:',sorted(positive))

# A nonempty class is (edge count, clique number), the empty class is (0,1).
U = 2520
def cap(z,t):
    k,w = z
    return min(k,t*t//4 if w==2 else comb(t,2))
@lru_cache(None)
def edge(D,d,a,b,c,spare):
    size = max(a[1],b[1],c[1])
    best = -100*U
    for t in range(size+spare+1):
        allowed = max(cap(a,t), max(cap(b,j)+cap(c,t-j) for j in range(t+1)))
        missing = comb(t,2)-allowed
        assert missing>=0 and U%D==0
        best=max(best,U*(t-2)-U//2*(D+d-2)-U//D*missing)
    return best

@lru_cache(None)
def local(z,a,b,c,spare):
    k,w = z
    if not k: return 0
    if not spare:
        return U*(k*(max(a[1],b[1],c[1])-2)-(k-comb(w,2)+comb(w,2)*(w-2)))
    def top(d):
        return max(edge(D,d,a,b,c,spare) for D in range(d,k+1))
    if w>=3:
        r = comb(w,2)
        return r*top(w-1)+(k-r)*top(1)
    matching = k*edge(1,1,a,b,c,spare)-U*comb(k,2)
    if k==1: return matching
    adjacent = 2*max(edge(D,1,a,b,c,spare) for D in range(2,k+1))+(k-2)*top(1)
    return max(matching,adjacent)

def allocations(total,n):
    if n==1:
        yield (total,)
        return
    for x in range(total+1):
        for rem in allocations(total-x,n-1):
            yield (x,)+rem

def states(k):
    return [(k,w) for w in range(2,5) if comb(w,2)<=k] if k else [(0,1)]

print('Active edges, allocations after normalizing a largest class to 0, best times',U)
for K in range(1,10):
    cnt = Counter()
    for counts in allocations(K,11):
        if counts[0]!=max(counts):continue
        for z in product(*(states(k)for k in counts)):
            score = sum(local(z[i],z[i-1],z[i-3],z[i-5],9-K) for i in V)
            cnt[score]+=1
    print(K,sum(cnt.values()),max(cnt))
    assert max(cnt)<U
