"""Exact tests for the cyclic order, the high pairs and the edit obstruction."""
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(k):
    n = 3*k
    V = range(n)

    def arc(i,j):
        return (j//k - i//k) % 3 == (1 if i%k+j%k < k else 2)

    def face(x,y,z):
        if x//k == y//k == z//k:
            return False
        if x%k == y%k == z%k and len({x//k,y//k,z//k}) == 3:
            return False
        return not ((arc(x,y) and arc(x,z)) or (arc(y,x) and arc(y,z))
                    or (arc(z,x) and arc(z,y)))

    N = [[sum(1 << z for z in V if face(i,j,z)) for j in V] for i in V]
    for i,j,l in combinations_with_replacement(V,3):
        if N[i][j] >> l & 1:
            assert not N[i][j] & N[j][l] & N[i][l]
    for i in V:
        assert sum(row.bit_count() for row in N[i]) == 5*k*k-2

    def B(i,j):
        outside = ((1 << n)-1) ^ N[i][j]
        pair_loss = sum((outside & N[i][l] & N[j][l]).bit_count()
                        for l in V if outside >> l & 1)
        return N[i][j].bit_count()**2 - pair_loss

    G = [sum(1 << j for j in V if B(i,j) >= 4*k*k) for i in V]
    order = [(x//k)*k+k-1-x%k for x in V]
    for x,y in product(V, repeat=2):
        diff = abs(order[x]-order[y])
        assert (G[x] >> y & 1) == (k < diff < 2*k)
        overlap = max(0, k-min(diff, n-diff))
        tie = (x != y and x%k == y%k)
        assert N[x][y].bit_count() == 2*k-overlap-tie
        assert G[x].bit_count() == k-1
        if G[x] >> y & 1:
            assert not G[x] & G[y]
    for i,j in product(range(k),repeat=2):
        assert N[i][j].bit_count() == k+abs(i-j)
        assert N[i][k+j].bit_count() == 2*k - max(j-i,0) - (i==j)
        if i <= j:
            assert (G[i]&G[j]&N[i][j]).bit_count() == min(i,k-i)+min(k-j-1,j)
            assert (G[i]&G[k+j]&N[i][k+j]).bit_count() == min(j-i-1 if i<j else 0,
                                                            max(k-i-j-1,i+j-k))
    for i in V:
        counts = sorted((G[i]&G[j]&N[i][j]).bit_count() for j in V if not G[i] >> j & 1)
        assert all(rank <= 6*t+6 for rank,t in enumerate(counts,1))
    if k >= 3:
        # Trial on three consecutive pairs, scaled by two for integer weights.
        s = 2*k-2
        v = [2*s-1, -2*(2*s-3), 2*s-1] + [0]*(k-3)
        u = v + [-z for z in v] + [0]*k
        q = sum(u[x]*u[y]*N[x][y].bit_count() for x,y in product(V,repeat=2))
        assert q == 16*(s-1)
        base = 4*s

        def total(sign):
            weights = [base+sign*t for t in u]
            assert min(weights) >= 0 and sum(weights) == base*n
            return sum(weights[x]*weights[y]*weights[z] for x,y,z in product(V,repeat=3)
                       if N[x][y] >> z & 1)

        old = n*(5*k*k-2)*base**3
        assert total(1) + total(-1) == 2*old + 6*base*q
        # Global alternating perturbation on two columns. Twice the weights.
        prefix = [0] + [(-1)**i for i in range(k-1)] + [0]
        v = [prefix[i+1]-prefix[i] for i in range(k)]
        u = v + [-z for z in v] + [0]*k
        q = sum(u[x]*u[y]*N[x][y].bit_count() for x,y in product(V,repeat=2))
        assert q == 2*(k-3)
        base = 2
        old = n*(5*k*k-2)*base**3
        assert total(1) + total(-1) == 2*old + 6*base*q
        if k%2 == 1:
            v = [2*(-1)**i for i in range(k)]
            u = [-1] + [0]*(k-2) + [1] + v + [-i for i in v]
            q = sum(u[x]*u[y]*N[x][y].bit_count() for x,y in product(V,repeat=2))
            assert q == 2*(k-1)
            assert total(1) + total(-1) == 2*old + 6*base*q
    if k >= 4:
        a,b,c = 0,k+2,2*k+1
        assert face(a,b,c)
        assert B(a,b)+B(b,c)+B(c,a) >= 12*k*k - 12*k
    if k%2 == 0:
        lost = sum((G[i] >> j & 1) and (order[i]<n//2)==(order[j]<n//2)
                   for i,j in product(V,repeat=2))
        assert lost == k*(k-2)//2
    print(k, n, 5*k*k-2, k-1)


print("k, n, ordered link size, high degree")
for k in [*range(1,13),16,24,32]:
    check(k)
