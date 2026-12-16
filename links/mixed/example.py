"""Exact weighted family illustrating positive cyclic triangles and mixed holes."""
from itertools import combinations_with_replacement, permutations, product
from fractions import Fraction as F

# Types 0..3 form the small component. Types 4..8 form the cyclic three groups.
V = range(9)
col = {4:0, 5:0, 6:0, 7:1, 8:2}
D = {(0,3),(1,2),(2,3),(3,1)}
D.update((i,j) for i in col for j in V if j<4 or (col[j]-col[i])%3==1)
O = [{j for j in V if (i,j) in D} for i in V]
M = [{j for j in V if j not in O[i] and i not in O[j]} for i in V]

def h(*t):
    i,j,k = sorted(t)
    if i == j:
        return k in O[i]
    if j == k:
        return i in O[j]
    if k < 4:
        return i == 0
    if j < 4:
        return False
    if i < 4:
        return col[j] == col[k] and (i,j,k) != (0,4,5)
    cc = [col[x] for x in t]
    return len(set(cc)) == 3 or any(cc.count(a)==2 and (a+1)%3 in cc for a in cc)

def cyc(i,j,k):
    return j in O[i] and k in O[j] and i in O[k]

assert all(not all(h(*s) for s in (t[:i]+t[i+1:] for i in range(4)))
           for t in combinations_with_replacement(V,4))
assert all(not h(x,y,z) for x in V for y,z in product(O[x],repeat=2))
assert all(x not in O[y] for x in V for y in O[x])
assert all(cyc(i,j,k) or cyc(i,k,j) for x in V for i,j,k in product(M[x]|O[x],repeat=3)
           if h(x,i,j) and h(x,i,k) and h(x,j,k))
assert h(0,1,2) and h(0,1,3) and h(0,2,3) and cyc(1,2,3)
assert 5 in M[4] and 0 in O[4] and not h(4,5,0)

def test(s):
    w = [2,2,2,2,1,1,s-2,s,s]
    n = sum(w)
    def mass(S):
        return sum(w[x] for x in S)
    q = list(map(mass,O))
    p = sum(w[i]*w[j]*w[k] for i,j,k in product(V,repeat=3) if h(i,j,k))
    Q = sum(w[i]*q[i] for i in V)
    assert Q == 3*s*s + 24*s + 16 and 3*Q >= n*n
    e = b = T = C = 0
    for x in V:
        for y in M[x]:
            assert mass(z for z in M[x]|O[x] if h(x,y,z)) <= 2*q[x]
            b += w[x]*w[y]*mass(u for u in O[x] if not h(x,y,u))
            for z in M[x]:
                if h(x,y,z):
                    e += w[x]*w[y]*w[z]
                    T += w[x]*w[y]*w[z]*mass(u for u in O[x] if h(x,y,u) and h(x,z,u))
        for y in O[x]:
            assert mass(z for z in M[x]&M[y] if h(x,y,z)) <= q[x]
            C += 2*w[x]*w[y]*mass(z for z in O[y] if x in O[z] and not h(x,y,z))
    assert (b,e,T,C) == (4,16,32,48) and e > 3*b and 4*T <= n*C
    assert p == 15*s**3 + 72*s**2 + 228
    assert 9*p <= 5*n**3
    print("s",s,"p",F(p,n**3),"Q",F(Q,n*n),"b,e,T,C numerators",b,e,T,C)

if __name__ == "__main__":
    for s in (3,4,12,100,1000):
        test(s)
