"""Exact independent checks. Each mask specifies the allowed internal states."""
from itertools import product, combinations
from fractions import Fraction as F


def tuples(n, k):
    return product(range(n), repeat=k)


def free(n, table):
    return not any(table[a,b,d] and table[a,c,e] and table[b,c,f] and table[d,e,f]
                   for a,b,c,d,e,f in tuples(n,6))


def diagonal():
    result = {}
    for values in tuples(2,8):
        if values[0] or values[7]:
            continue
        if sum((-1)**sum(key)*v for key,v in zip(tuples(2,3),values)):
            continue
        _,c,b,bc,a,ac,ab,_ = values
        x,y,z = a+b-ab,b+c-bc,a+c-ac
        if min(x,y)<0 or x*y<z*z or not free(2, dict(zip(tuples(2,3),values))):
            continue
        result[sum(v<<i for i,v in enumerate(values))] = values
    assert sorted(result) == [0,12,34,36,48,60,68,102]
    del result[0]
    count = 0
    for tables in product(result.values(),repeat=3):
        T = {key:v for edge,data in zip(combinations(range(3),2),tables)
             for key,v in zip(product(edge,repeat=3),data)}
        def x(a,b):
            return T[a,b,b]+T[b,a,b]-T[a,a,b]
        def y(a,b):
            return T[b,a,b]+T[b,b,a]-T[b,a,a]
        # Fill the six undetermined entries. Then test both polarizations.
        for a,b,c in tuples(3,3):
            l = 2*(T[a,c,c]+T[c,b,c])-x(a,c)-x(b,c)+x(a,b)
            r = 2*(T[a,b,a]+T[a,a,c])-y(a,b)-y(a,c)+y(b,c)
            if l != r or l not in (0,2) or 2*T.get((a,b,c),l//2) != l:
                break
            T[a,b,c] = l//2
        else:
            count += 1
            assert not free(3,T)
    assert count == 32
    print('diagonal: 7 active binary tables, 32/343 pass polarization, 0 survive')


def links():
    for name, rule in [('cut',lambda a,b,c:a<b),('xor',lambda a,b,c:a!=b),
                       ('cycle',lambda a,b,c:a==c!=b)]:
        forbidden = [key for key in tuples(2,3) if rule(*key)]
        def legal(G):
            n = len(G)
            def g(a,b,r):
                return (G[a][b]>>r)&1
            for x,y in combinations(range(n),2):
                if len({g(x,y,r)+g(y,x,r)-g(x,x,r)-g(y,y,r) for r in range(2)})>1:
                    return False
            return not any(g(a,b,r) and g(a,c,s) and g(b,c,u)
                           for a,b,c in tuples(n,3) for r,s,u in forbidden)
        heavy = []
        for a,b,c,d in tuples(4,4):
            if legal(((a,b),(c,d))):
                assert 3 not in (a,d)
                if b.bit_count()+c.bit_count()>2:
                    heavy.append((a,b,c,d))
        assert heavy == [(0,3,3,0)]
        for a,b,c,d,e in tuples(4,5):
            if legal(((0,3,a),(3,0,b),(c,d,e))):
                assert sum(i.bit_count() for i in (a,b,c,d))<=4
        print(name, 'heavy', heavy, 'all third-state tests passed')


def gaps():
    # Positive cubic Bernstein coefficients certify both strict gaps.
    for lo,hi,gap in [
        (F(1,2), F(1), lambda x:F(5,9)-F(17,8)*x*(1-x)-x*x*(2*x-1)/2),
        (F(1,2), F(2,3), lambda x:(3*x-1)*F(5,9)-x**3-F(9,8)*x*x*(1-x)
         -2*(1-x)**2*(2*x-1))]:
        step = (hi-lo)/32
        coeffs = []
        for i in range(32):
            a,b,c,d = [gap(lo+(i+F(j,3))*step) for j in range(4)]
            coeffs.extend((a,(-5*a+18*b-9*c+2*d)/6,(2*a-9*b+18*c-5*d)/6,d))
        assert min(coeffs)>0
        print('gap on',lo,hi,'>=',min(coeffs))


if __name__ == '__main__':
    diagonal()
    links()
    gaps()
