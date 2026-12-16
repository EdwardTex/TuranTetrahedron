"""Independent mask checks, including the use of repeated states."""
from itertools import product
from fractions import Fraction as Q

bits = (0,1)
masks = (frozenset(),frozenset([0]),frozenset([1]),frozenset(bits))
def delta(m):
    return int(1 in m)-int(0 in m)

def corner(m):
    if any(delta(m[a,0])!=delta(m[a,1]) for a in bits):
        return False
    for a,b,c in product(bits,repeat=3):
        for r,s in product(m[a,b],m[a,c]):
            if r!=s and m[b,c]:
                return False
    return True

count = 0
for row in product(masks,repeat=4):
    M = dict(zip(product(bits,repeat=2),row))
    if not corner(M) or len(M[0,0])!=1:
        continue
    assert all(M[a,0]==M[a,1] and len(M[a,0])<=1 for a in bits)
    count += 1
print('legal squares with active first row',count)

count = 0
for x,y,z in product(masks,repeat=3):
    if len(x)==2 or len(z)!=1 or delta(x)!=delta(y):
        continue
    # ijii with the same c on the last two ji pairs.
    if any(r!=s for r,s,t in product(y,y,z)):
        continue
    assert x==y
    for r in bits:
        if 1-r in z and r not in x:
            assert r not in y and r not in z
    count+=1
print('cross masks with active late row',count)

# Minimize the probability that X accepts r and Z accepts 1-r.
# Both 0 labels use a prefix and both 1 labels a suffix.
def selections(n):
    for a in range(n+1):
        for b in range(n+1-a):
            yield [0]*a+[None]*(n-a-b)+[1]*b
n = 12
count = 0
for x,z in product(selections(n),repeat=2):
    active = 0
    for r in bits:
        hit = Q(sum(a==r and b==1-r for a,b in zip(x,z)),n)
        marg = Q(x.count(r),n)
        opp = Q(z.count(1-r),n)
        assert hit==max(0,marg+opp-1) and hit<=marg*opp
        active += int(hit>0)
    assert active<=1
    count+=1
print('couplings on denominator 12',count)

# Without ordinary optimality a legal XOR alphabet need not have
# any external support. Check all edge colors on a tetrahedron.
for a,b,c,d,e,f in product(bits,repeat=6):
    assert not (a!=b and a!=c and b!=c and d!=e)
print('one-letter XOR: legal, density',Q(sum(a!=b for a,b in product(bits,repeat=2)),4))
