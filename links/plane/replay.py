"""Independent finite checks for the three-letter proof."""
from itertools import product
from fractions import Fraction as Q


def tables():
    # Exhaust over any two cross states a,b. State 0 is an active row.
    # Four masks list accepted internal bits in the order aa,ab,ba,bb.
    masks=[frozenset(v for v,t in enumerate(p) if t) for p in product(range(2),repeat=2)]
    def shift(s):
        return (1 in s)-(0 in s)
    ok=[]
    for table in product(masks, repeat=4):
        def g(x,y):
            return table[2*x+y]
        if any(shift(g(x,0))!=shift(g(x,1)) for x in range(2)):
            continue
        if any(g(y,z) and any(r!=s for r in g(x,y) for s in g(x,z))
               for x,y,z in product(range(2),repeat=3)):
            continue
        assert all(len(g(x,x))<=1 for x in range(2))
        if g(0,0):
            assert g(0,0)==g(0,1) and g(1,0)==g(1,1)
            ok.append(table)
    assert len(ok)==6
    print('pairs of cross states with first row active:',len(ok))


def rainbow():
    # A sign at j and a sign at k, conditioned on the state jk.
    # The last letter i can be duplicated. Test every possible table.
    for mode in ('fork','path'):
        allowed=[]
        for data in product(range(2),repeat=4):
            cells=[(i//2,i%2) for i,b in enumerate(data) if b]
            if any((a==b if mode=='fork' else b!=d) for (a,b),(c,d) in product(cells,repeat=2)):
                continue
            if mode=='fork':
                assert all(a!=b for a,b in cells)
            else:
                assert len({b for _,b in cells})<=1
            allowed.append(data)
        print(mode,'legal supports:',len(allowed))
        assert len(allowed)==(4 if mode=='fork' else 7)
    for a,b in product([Q(i,16) for i in range(17)],repeat=2):
        for v,u in [(Q(1,3),Q(1,3)),(Q(2,9),Q(4,7)),(Q(1,5),Q(3,10))]:
            w=1-u-v
            d=w*w/2+w*(v+u)+2*v*v*a*(1-a)+2*u*u*b*(1-b)+2*v*u*(a+b-2*a*b)
            assert d+(v*(2*a-1)+u*(2*b-1))**2/2==Q(1,2)


def graph():
    # Six possible directed claims, one for each ordered letter pair.
    edges=[(i,j) for i,j in product(range(3), repeat=2) if i!=j]
    survivors=[]
    for mask in product(range(2), repeat=6):
        arcs={e for e,t in zip(edges,mask) if t}
        if any(a==c or b==c for (a,b),(c,d) in product(arcs,repeat=2)
               if (a,b)!=(c,d)):
            continue
        if len({j for i,j in arcs})==1 and len(arcs)==2:
            continue # no remaining external letter for this empty target
        survivors.append(arcs)
    assert len(survivors)==7 and max(map(len,survivors))==1
    print('claim graphs after fork, reverse, path and empty-target restrictions:',len(survivors))
    # In the remaining one-arrow case the common contribution from
    # distinct letters cancels in the difference of the two degrees.
    assert (Q(1)+Q(1,2)+2-(Q(1,2)+1+Q(1,2)+1))/9==Q(1,18)


def empty():
    # Both orientations on one ordered cell yield the alternating square.
    # Enumerate all deterministic assignments on ordered cells. Keep
    # exactly one outward class both before and after the root.
    arcs=[(a,b) for a,b in product(range(3),repeat=2) if a!=b]
    good=[]
    for data in product(range(2),repeat=6):
        A=dict(zip(arcs,data))
        if not all(sum(A[i,j] for j in range(3) if i!=j)==1 and
                   sum(1-A[j,i] for j in range(3) if i!=j)==1 for i in range(3)):
            continue
        assert all(A[i,j]!=A[j,i] for i,j in arcs)
        good.append(data)
    assert len(good)==2
    print('empty internal tables, deterministic orientations:',len(good))


def spectral():
    # Blow-up types, including repeated labels. Check the polynomial
    # identity for the two possible nonzero eigenvalues over Q.
    for sign,vals in [((1,),[Q(1,9)]),((1,2),[Q(1,12),Q(1,36)])]:
        V=list(product(range(len(sign)),range(3)))
        def out(a,b):
            return (b[1]-a[1])%3==sign[min(a[0],b[0])]
        def H(a,b,c):
            return len({a[1],b[1],c[1]})>1 and not any(
                out(x,y) and out(x,z) for x,y,z in [(a,b,c),(b,c,a),(c,a,b)])
        assert not any(H(a,b,c) and H(a,b,d) and H(a,c,d) and H(b,c,d)
                       for a,b,c,d in product(V,repeat=4))
        n=len(V)
        h=[[Q(sum(H(a,b,c) for c in V),n) for b in V] for a in V]
        p=sum(map(sum,h))/n**2
        assert p==Q(5,9)
        G=[[(p-t)/n for t in row] for row in h]
        def mult(A,B):
            return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
        def trace(A):
            return sum(A[i][i] for i in range(n))
        P=G
        for lam in vals:
            P=mult(P,[[x-lam*(i==j) for j,x in enumerate(row)] for i,row in enumerate(G)])
        assert not any(any(row) for row in P)
        assert trace(G)==2*sum(vals) and trace(mult(G,G))==2*sum(x*x for x in vals)
        print('signs',sign,'density',p,'nonzero eigenvalues, each twice:',*[str(x) for x in vals])


if __name__=='__main__':
    tables()
    rainbow()
    graph()
    empty()
    spectral()
