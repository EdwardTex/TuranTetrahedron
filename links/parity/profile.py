from collections import Counter
from itertools import combinations as choose
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("enable assertions")
def profile(H,n):
    V=range(n)
    P=list(choose(V,2))
    Q=[r for r in choose(V,4) if len(set(choose(r,3))&H)%2]
    deg=lambda U,t:Counter(p for v in U for p in choose(v,t))
    h,r=deg(H,1),deg(Q,1)
    a=(n-2)//3
    B={r[x,]-a*h[x,]for x in V}
    assert len(B)==1
    if n%3==0:
        k=n//3
        d,w=deg(H,2),deg(Q,2)
        assert all(w[p]==(k-1)*(k+d[p])for p in P)
    return len(Q),a,B.pop()
N=0
for n,m,k in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138],[1,3,7,14,23,36,54,75,102,136,174]):
    rows=(Path(sys.argv[1])/f'{n}.dat').read_text().splitlines()
    assert len(rows)==m
    A=set()
    for s in rows:
        H={tuple(sorted(int(i,16)for i in t))for t in s.split()}
        assert len(H)==k
        A.add(profile(H,n))
    assert len(A)==1
    print('quartet',n,m,*A.pop())
    N+=m
assert N==218
for n in range(9,14):
    V=[list(map(int,row.split())) for row in Path(sys.argv[2]).read_text().splitlines()if int(row.split()[0])==n]
    assert len(V)==[2,20,40,4,138][n-9]
    print('partitions',n,len(V),*(sum(row[i]>0 for row in V)for i in range(2,5)))
