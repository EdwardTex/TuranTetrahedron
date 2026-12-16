"""The degree-three example and exact row accounts. Python standard library."""
from fractions import Fraction
from itertools import combinations_with_replacement, combinations, product, permutations
V = range(8)
O = [{1,4,7},{4,6,7},{3,4,5},{0,1,7},{3,5,6},{0,1,6},{0,2,3},{2,5,6}]
I = [{j for j in V if i in O[j]} for i in V]
M = [set(V)-a-b for a,b in zip(O,I)]
assert __debug__ and all(len(O[i])==3 and not I[i]&O[i] and i in M[i] for i in V)
def H(t):
    return any(j in O[i] for i,j,k in permutations(t)) and not any(
        j in O[i] and k in O[i] for i,j,k in permutations(t))
assert all(not all(H(t) for t in combinations(q,3))
           for q in combinations_with_replacement(V,4))
d = [sum(H((x,y,z)) for y,z in product(V,repeat=2)) for x in V]
p = Fraction(sum(d),len(V)**3)
assert p==Fraction(33,64)
assert 0 in M[2] and 1 in M[2] and 1 in O[0]
print('density',p,'ordered link sizes',d,'blank sizes',list(map(len,M)))
lhs=rhs=variation=0
for x,y in product(V,repeat=2):
    if y not in M[x]:
        continue
    a = O[x]&M[y]
    f = O[x]&O[y]
    b = M[x]&I[y]
    if a:
        assert not (O[y]&M[x])
        assert all(a|f <= O[u]&O[x] for u in b)
        lhs+=len(a)**2
        variation+=max(len(M[y])-len(M[x]),0)*(len(a)+len(f))
        rhs+=len(b)*(len(a)+len(f))-len(a)*len(f)
assert lhs<=variation+rhs and rhs<=0
print('transport',lhs,rhs,variation)
