from itertools import product,combinations
from fractions import Fraction as Q
V=list(product(range(3),range(2))) # bit 1 denotes active
def face(*xyz):
    distinct={x for x,s in xyz}
    if len(distinct)==3:return 1
    if len(distinct)==1:return int(sum(s for x,s in xyz)==2)
    x=next(x for x in distinct if sum(i==x for i,s in xyz)==2)
    y,b=next((i,s) for i,s in xyz if i!=x)
    core=all(s for i,s in xyz if i==x)
    return int((y==(x+1)%3 and not core) or (x==(y+1)%3 and core and b))
for z in product(V,repeat=4):
    assert sum(face(*t) for t in combinations(z,3))<=3
print("K4 test",len(V)**4)
for p in range(1,10):
    for n in range(1,p+1):
        t=Q(n,p)
        w={(i,b):(t if b else 1-t)/3 for i,b in V}
        for x in V:
            deg=sum(w[y]*w[z]*face(x,y,z) for y,z in product(V,repeat=2))
            assert deg==Q(5,9),(x,t,deg)
print("45 weighted configurations, 270 rooted densities = 5/9")
# Additional finite examples using distinct vertices.
for q in (3,5,7,9,11):
    for k in range(q+1):
        X=[(i,int(j<k)) for i in range(3) for j in range(q)]
        e=sum(face(*u) for u in combinations(X,3))
        # Correct for repeated original vertices on a template face.
        assert 2*e==5*q**3-3*q*q
print("finite examples: edge count equals (5q^3-3q^2)/2")
