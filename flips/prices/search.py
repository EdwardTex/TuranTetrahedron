"""Optional discovery step using scipy.optimize.milp. Verify the answer in integers."""
import numpy as np
from scipy.optimize import LinearConstraint, milp
from itertools import product
from check import V, H, supports, verify

def orbit(i,j,k,t):
    return min(((x-y)%11,(z-y)%11,(t-y)%11)
               for x,y,z in [(i,j,k),(j,k,i),(k,i,j)])

def build():
    keys = sorted({orbit(i,0,k,t) for i,k,t in product(V,repeat=3)
                   if not H(0,i,k) and H(0,i,t) and H(0,k,t) and H(i,k,t)})
    assert len(keys) == 53
    index = {key:p for p,key in enumerate(keys)}
    def unit(i,k,t):
        u = np.zeros(len(keys),dtype=int)
        key = orbit(i,0,k,t)
        if key in index:
            u[index[key]] = 1
        return u
    eq, rhs = [], []
    for i,k in product(V,repeat=2):
        if H(i,0,k):
            continue
        eq.append(sum(unit(i,k,t) for t in V))
        rhs.append(0 if H(i,0,0) or H(0,k,k) or H(k,i,i) else 5)
    X,Y,P,Q = [],[],[],[]
    for i,t in product(V,repeat=2):
        if not H(i,0,t):
            continue
        for s in supports(0):
            if not s:
                continue
            x,y,p,q = np.zeros((4,len(keys)),dtype=int)
            for k in s:
                a,b = (0,1) if H(0,k,k) else (1,3-(i,0,t).count(k))
                for c,d in [(i,t),(t,i)]:
                    u = unit(c,k,d)
                    x += a*u
                    y += b*u
                    p += u
                    if k not in (c,0):
                        q += u
            X.append(x)
            Y.append(y)
            P.append(p)
            Q.append(q)
    X,Y,P,Q,E = map(np.array,(X,Y,P,Q,eq))
    def solve(A,b,B,d):
        res = milp(np.zeros(A.shape[1]), integrality=1,
                   constraints=[LinearConstraint(A,-np.inf,b),LinearConstraint(B,d,d)])
        assert res.success
        u = np.rint(res.x).astype(int)
        assert (u>=0).all() and (A@u<=b).all() and (B@u==d).all()
        return u
    a,b = np.split(solve(np.block([[X,0*X],[Y,X],[0*X,Y]]),
                         np.repeat([3,17,24],len(X)),
                         np.block([[E,0*E],[0*E,E]]),np.repeat([3,9],len(E))),2)
    w = solve(np.vstack([P,Q]),np.repeat([5,4],len(X)),E,rhs)
    print("MILP orbits",len(keys))
    def price(i,j,k,t):
        key = orbit(i,j,k,t)
        if key not in index:
            return (0,0,0)
        r = index[key]
        return int(a[r]),int(b[r]),int(w[r])
    verify(price)
    for name,width in [("rows",6),("second",3)]:
        def entry(i,k,t):
            u,v,c = price(i,0,k,t)
            if width == 6:
                assert v < 10 and 10*u+v < 64
                return 10*u+v
            return c
        packed = [[sum(entry(i,k,t) << (width*t) for t in V) for k in V] for i in V]
        print("def",name,": List (List Nat) :=",packed)

if __name__ == "__main__":
    build()
