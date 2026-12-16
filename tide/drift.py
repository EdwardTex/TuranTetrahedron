"""Exact check of the random reweighting example. Uses only Python integers."""
import witness as w
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import prod

if not __debug__:
    raise RuntimeError("Assertions required")

def run(weights):
    # The only face is 012. Vertex 3 is isolated.
    D = sum(weights)
    q = F(6*prod(weights[:3]), D**3)
    weight = max(map(abs,w.alpha))+max(map(abs,w.beta))+sum(100*a[-1] for a in w.proof["filters"])
    for (b,g),(k,d,pos,off) in w.factors.items():
        if b==6:
            for i in range(k):
                weight+=max(abs(w.column(b,g,j)[i]) for j in range(d))**2
    @cache
    def mask(p):
        return sum((set(p[i] for i in t)=={0,1,2})<<j for j,t in enumerate(w.U[len(p)]))
    @cache
    def score(x,y,z):
        g = x%16
        a = 0
        if g in w.four:
            ids = w.flags(5,4,g)[1]
            a += w.pair(6,g,ids[x],ids[y])
        hit = w.select(x)&w.select(y)&w.select(z)
        return a + sum(100*v for j,(_,_,v) in enumerate(w.proof["filters"]) if hit>>j&1)
    acc = 0
    for p in product(range(4),repeat=7):
        x,y,z = [mask(p[:4]+(j,)) for j in p[4:]]
        a = w.alpha[w.flags(4,1,0)[1][mask(p[4:5]+p[:3])]]
        b = w.beta[w.flags(5,1,0)[1][mask(p[4:5]+p[:4])]]
        acc += prod(weights[i] for i in p)*(q.denominator*mask(p[4:])-q.numerator)*(a-b+score(x,y,z))
    theta = F(acc, q.denominator * D**7 * weight)
    print("weights",weights,"q",q,"W",F(weight,w.M**2),"theta",theta)
    print("expected gain at least",5*theta**2/32,float(5*theta**2/32))
    return theta
if __name__=="__main__":
    assert run([3,3,3,1])>0
