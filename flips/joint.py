"""Check the 11-colour construction independently, allowing all label repetitions."""
from itertools import combinations, combinations_with_replacement as mult, product
from math import comb
from fractions import Fraction

if not __debug__: raise RuntimeError("Assertions required")
row = [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
proj = [*range(11),0,10,5,3]
allowed = [{0,2,4},{6,8,10},{1,3,5},{1,3,10}]
targets = [12,13,11,11]
def face(t, new):
    i,j,k = sorted(t)
    if new and j >= 11 and (j==i or j==k):
        other = k if j==i else i
        return other!=j and (proj[other] in allowed[j-11] or other==targets[j-11])
    a,b,c = [proj[r] for r in t]
    return bool((row[(b-a)%11]>>((c-a)%11))&1)

for new in (False,True):
    for t in product(range(15),repeat=3):
        assert face(t,new)==face(t[::-1],new)==face(t[1:]+t[:1],new)
    for q in mult(range(15),4):
        assert not all(face(t,new) for t in combinations(q,3))
    print("Checked",comb(18,4),"four-label multisets, rewritten =",new)

def counts(m,r,a):
    w = [m]*11+[r,r,r,a]
    for i in range(11,15):
        w[proj[i]]-=w[i]
    assert min(w)>=0
    out = [0,0]
    for i,j,k in mult(range(15),3):
        v = (comb(w[i],3) if i==k else comb(w[i],2)*w[k] if i==j else
             w[i]*comb(w[j],2) if j==k else w[i]*w[j]*w[k])
        for b in (0,1):
            if face((i,j,k),b):
                out[b]+=v
    assert out[1]-out[0]==comb(a,2)*(r-a)
    return out

assert counts(9,3,2)==[82863,82864]
assert counts(9,9,6)==[82863,82908]
for m in range(3,14):
    expected=sum(Fraction(comb(m,a)*2**a,3**m)*comb(a,2)*(m-a) for a in range(m+1))
    assert expected==Fraction(4,9)*comb(m,3)
    assert counts(m,3,2)[1]-counts(m,3,2)[0]==1
    for a in range(m+1): counts(m,m,a)
print("PASS 99 vertices:",counts(9,3,2),counts(9,9,6),"expected gain",Fraction(4,9)*comb(9,3))
