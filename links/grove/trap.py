"""Independent finite checks of the saturated examples, using unordered triples."""
from itertools import combinations, product
from math import comb
assert __debug__
def check(r):
    k=2*r
    V=list(product(range(3),range(r),range(2)))
    def face(t):
        colors={v[0] for v in t}
        if len(colors)==3:return True
        for a,b in combinations(t,2):
            if a[0]!=b[0]:continue
            z,=set(t)-{a,b}
            d=(z[0]-a[0])%3
            if a[1]!=b[1]:
                if d:return d==1
                continue
            if d:return d==2 and z[1]==a[1]
            return 0<(z[1]-a[1])%r<=r//2 or z[2]==0
        return False
    F={t for t in combinations(V,3) if face(t)}
    assert len(F)==(5*k**3-3*k**2)//2-3*r*(r-1)//2
    def audit(G):
        blocked=set()
        for q in combinations(V,4):
            missing=[t for t in combinations(q,3) if t not in G]
            assert missing
            if len(missing)==1:blocked.add(missing[0])
        return len(blocked)+len(G)==comb(len(V),3)
    assert audit(F)
    for x in V:
        def edge(y,z):return tuple(sorted((x,y,z))) in F
        A,B,C=([v for v in V if v[0]==(x[0]+i)%3]for i in range(3))
        assert all(edge(y,z)==(y[1]!=z[1]) for y,z in combinations(C,2))
        assert sum(edge(y,z) for y,z in combinations(B,2))==1
        for i in range(r):
            if not 0<(x[1]-i)%r<=r//2:continue
            u,v=[a for a in A if a[1]==i]
            assert edge(u,v) and all(edge(a,b)for a in (u,v)for b in B)
            assert not any(edge(a,c)for a in (u,v) for c in C)
    a,b=V[:2]
    T={t for t in F if a not in t or b not in t}
    T.update((a,b,z)for z in V if z[0]==1 and z!=(1,0,0))
    assert len(T)-len(F)==(r-3)//2
    audit(T)
    print('blocks per colour, vertices, faces, gain:',r,len(V),len(F),len(T)-len(F))
for r in (5,7,9,11):check(r)
