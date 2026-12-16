from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import sys
if not __debug__:raise RuntimeError("enable assertions")
def stats(n,row):
    H={tuple(sorted(int(i,16) for i in e)) for e in row.split()}
    def edge(*t):return tuple(sorted(t))in H
    total=marked=match=count=pairs=surplus=0
    for Y in combinations(range(n),3):
        if Y in H:continue
        W=[x for x in range(n) if all(edge(x,a,b)for a,b in combinations(Y,2))]
        assert W
        N=[0]*len(W)
        for i,j in combinations(range(len(W)),2):
            k=sum(edge(W[i],W[j],a) for a in Y)
            assert k<=1
            if k:
                N[i]|=1<<j;N[j]|=1<<i;pairs+=1
        @lru_cache(None)
        def solve(mask):
            if not mask:return 0,0
            i=mask.bit_length()-1
            rest=mask^(1<<i)
            a,b=solve(rest)
            alpha=max(a,1+solve(rest&~N[i])[0])
            for j in range(i):
                if (rest&N[i])>>j&1:
                    b=max(b,1+solve(rest^(1<<j))[1])
            return alpha,b
        a,b=solve((1<<len(W))-1)
        marked+=len(W)-a
        total+=len(W)
        match+=b
        count+=bool(b)
        surplus+=int(any(N) and a+b<len(W))
    return total,marked,match,count,pairs,surplus
if __name__=='__main__':
    root=Path(sys.argv[1])
    for n,k in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138]):
        rows=(root/f'{n}.dat').read_text().splitlines()
        assert len(rows)==k
        A=[stats(n,t)for t in rows]
        if n>=5:
            print(n,k,min((F(b,a),j)for j,(a,b,*_)in enumerate(A)),min(F(c,a) for a,b,c,*_ in A),sum(t[-1]for t in A),min(t[-2] for t in A),max(t[-2]for t in A))
