"""Independent small integer checks. Python 3, standard library."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import lcm

def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * t * det(minor(a, 0, i)) for i,t in enumerate(a[0]) if t)

def minor(a,i,j):
    return [row[:j]+row[j+1:] for row in a[:i]+a[i+1:]]

def audit(r):
    pairs = list(combinations(range(r), 2))
    seen = {}
    for w in product(range(-2, 3), repeat=len(pairs)):
        if r == 4 and all(w):
            continue
        A = [[0]*r for i in range(r)]
        for (i,j),x in zip(pairs,w):
            A[i][j] = A[j][i] = x
        if any(min(s)>0 and max(s)>1 for i,j,k in combinations(range(r),3)
               for s in [[abs(A[i][j]),abs(A[j][k]),abs(A[k][i])]]):
            continue
        d = det(A)
        if not d:
            continue
        den = lcm(*(Q(det(minor(A,i,j)), d*(1+(i==j))).denominator
                    for i in range(r) for j in range(i,r)))
        assert den <= 8
        seen[den] = seen.get(den, 0)+1
    print("rank",r,"denominator counts",dict(sorted(seen.items())))

for r in range(2,5):
    audit(r)
U = Q(219783668420166481,394408885067163152)
for m in range(1,4):
    for d in range(1, max(8,4*m)+1):
        n = m**3*d
        assert (5*n//9+1) > U*n

# Three transversal groups with the same row averages but a forbidden
# extension to four groups. The random bit depends on exactly two seeds.
def w(i,j,k,a,b):
    return (len({i,j,k})==3 or (i==j and k==(i+1)%3) or
            (j==k and i==(j+1)%3) or (k==i and j==(k+1)%3) or
            (i==j==k and a==b))

R = range(66)
mass = {}
for t in product(range(3),repeat=3):
    A = [[int(w(*t,a,b)) for b in R] for a in R]
    counts = set(map(sum,A)) | set(map(sum,zip(*A)))
    assert len(counts)==1
    mass[t] = Q(counts.pop(),66)
v = sum(mass.values())/27
assert Q(5,9)<v<U
assert all(sum(x for t,x in mass.items() if t[j]==i)==9*v
           for i,j in product(range(3), repeat=2))
assert w(0,0,0,0,0)
print("transversal test",v,"all-equal extension makes a tetrahedron")
