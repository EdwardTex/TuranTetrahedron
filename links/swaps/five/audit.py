"""Reconstruct cells by compatible extreme rays instead of successive cuts."""
from itertools import product, combinations
from contextlib import redirect_stdout
from math import gcd

with open("point-cases","w") as output, redirect_stdout(output):
    from weights import P, V

def dot(p,q):
    return sum(x*y for x,y in zip(p,q))

def cross(rows):
    # signed cofactors on positive supports of size at most four
    def det(a):
        if not a:
            return 1
        return sum((-1)**i*x*det([b[:i]+b[i+1:] for b in a[1:]]) for i,x in enumerate(a[0]))
    u = [(-1)**i*det([b[:i]+b[i+1:] for b in rows]) for i in range(len(rows)+1)]
    if min(u)>0 or max(u)<0:
        return (0,)*(5-len(u))+tuple(sorted(abs(x)//gcd(*u) for x in u))

rays = set(P)
for n in range(1,5):
    forms=[r for r in product([-1,0,1],repeat=n) if min(r)<0<max(r) and r>tuple(-i for i in r)]
    for rows in combinations(forms,n-1):
        if (r:=cross(rows)):
            rays.add(r)
assert len(rays)==125

# Include coordinate tests to tell the positive cells from the boundary.
forms = V + [tuple(int(i==j) for i in range(5)) for j in range(5)]
def signs(r):
    return tuple(sum(1<<i for i,v in enumerate(forms) if s*dot(r,v)>0) for s in (1,-1))

data = [(r,*signs(r)) for r in sorted(rays)]
cells = {(0,0)}
for r,a,b in data:
    cells.update({(x|a,y|b) for x,y in cells if not (x&b or y&a)})
cones = sorted(tuple(r for r,a,b in data if not (a&~x or b&~y)) for x,y in cells if x>>90&1)
assert len(cones)==4672 and sum(len(s)==1 for s in cones)==113
assert all(len(s)<=10 and signs(tuple(map(sum,zip(*s)))) in cells for s in cones)
print(len(cones))
for s in cones:
    print(len(s),*(v for p in s for v in p))
