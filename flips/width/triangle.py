"""Exact checks for the cut and the target-pair charging argument."""
from itertools import combinations, combinations_with_replacement, product

V = range(11)
row = [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def face(i,j,k):
    return (row[(j-i)%11] >> ((k-i)%11)) & 1

assert __debug__
assert all(face(i,j,k)==face(j,k,i)==face(j,i,k) for i,j,k in product(V,repeat=3))
assert not any(all(face(*s) for s in combinations(t,3))
               for t in combinations_with_replacement(V,4))

side = [0,1,4,7,9]
move = dict(zip(side,[9,10,2,5,5]))
assert all(face(i,j,k)==face(move[i],move[j],move[k])
           for i,j,k in product(side,repeat=3))
delta = [sum(move.get(i,i)==j for i in V)-1 for j in V]
assert delta == [-1,-1,1,0,-1,2,0,-1,0,0,1]
def tri(x,y,z):
    return sum(x[i]*y[j]*z[k]*face(i,j,k) for i,j,k in product(V,repeat=3))
def diag(x,y):
    return sum(x[i]*y[j]*face(i,i,j) for i,j in product(V,repeat=2))

one = [1]*11
assert [tri(one,one,one),tri(delta,one,one),tri(delta,delta,one),
        tri(delta,delta,delta)]==[693,0,-12,42]
assert [diag(x,y) for x,y in product([one,delta],repeat=2)]==[33,0,0,0]
for m in range(1,10):
    for r in range(m+1):
        pairs = [(i,move.get(i,i) if j<r else i) for i,j in product(V,range(m))]
        gain = sum(face(a,b,c)-face(i,j,k)
                   for (i,a),(j,b),(k,c) in combinations(pairs,3))
        assert gain==r*r*(7*r-6*m)
print('Cut and exact counts verified for 0 <= r <= m <= 9.')

# Test the charging bound against all triangle-free pivot graphs on x,y
# and up to five targets. Nonpivot pairs are debited at the cheapest
# permitted endpoint. Use integer/rational arithmetic only.
def extend(edges,n):
    if n==0:
        yield edges
        return
    v = n+1
    for e in extend(edges,n-1):
        for mask in range(1<<v):
            if any(mask>>i&1 and mask>>j&1 for i,j in e):
                continue
            yield e | {(i,v) for i in range(v) if mask>>i&1}

for n in range(6):
    count=0
    for e in extend({(0,1)},n):
        left=right=0
        for i,j in combinations(range(2,n+2),2):
            if (i,j) in e:
                continue
            if (0,i) in e or (0,j) in e:
                left+=1
            elif (1,i) in e or (1,j) in e:
                right+=1
            else:
                break
        else:
            count+=1
            for D in range(1,8):
                for d in range(1,D+1):
                    assert 2*D*d*(n-2) <= D*d*(D+d-2)+2*d*left+2*D*right
    print(n,'targets,',count,'admissible labelled graphs')
