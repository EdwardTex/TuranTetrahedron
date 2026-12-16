"""Independent matrix check of the ordered-sign identity on up to seven rows."""
from itertools import product, combinations


def check(s):
    k = len(s)
    V = range(3*k)

    def arc(i, j):
        return int((j-i) % 3 == s[min(i//3, j//3)])

    def edge(i, j, h):
        return (len({i % 3, j % 3, h % 3}) > 1
                and not (arc(i, j) and arc(i, h))
                and not (arc(j, h) and arc(j, i))
                and not (arc(h, i) and arc(h, j)))

    d = [[0 for _ in V] for _ in V]
    links = [set() for _ in V]
    for i, j, h in combinations(V, 3):
        if edge(i, j, h):
            for x, y, z in [(i,j,h), (j,i,h), (h,i,j)]:
                d[x][y] += 1
                d[x][z] += 1
                links[x].add((y, z))
    later = [tuple(arc(u, x) for x in V) for u in V if u >= 3]
    inside = [tuple(int((3*t+c, 3*r+c) in links[x]) for x in V)
              for r in range(2, k) for t in range(1, r) for c in range(3)]
    for i in V:
        for j in range(i+1):
            W = sum(u[i]*u[j] for u in later)
            T = sum((2+h//3)*u[i]*u[j] for h, u in enumerate(later))
            T += sum(2*u[i]*u[j]-u[i]-u[j] for u in inside)
            T += (k-1)*(k-2)
            A = len(links[i] & links[j])
            assert d[i][j] == 2*k-1-W-k*(i==j)
            assert A == k*(i==j)+k*(k-1)+W+T

count = 0
for k in range(1, 8):
    for s in product([1,2], repeat=k-1):
        check((1,)+s)
        count += 1
print('matrix identities checked on', count, 'sign words up to seven rows')
