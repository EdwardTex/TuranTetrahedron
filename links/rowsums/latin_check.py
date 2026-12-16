from itertools import product, permutations, combinations
from collections import Counter
C=range(3)
I=list(product(C,repeat=2))
sets=[set(t)for n in (1,2)for t in combinations(C,n)]
def solve():
 opt={(i,j):[(a,b) for a,b in product(sets,repeat=2) if all((-u-v)%3 in [i,j]for u in a for v in b)]for i,j in I}
 def ok(t):
    return set.union(*t)=={0,1,2} and not set.intersection(*t)
 rows=[]
 for i in C:
    rows.append([tuple(zip(*t)) for t in product(*(opt[i,j]for j in C)) if all(ok(z)for z in zip(*t))])
 assert list(map(len,rows))==[69]*3
 B=Counter()
 for M in product(*rows):
    if not all(ok([M[i][a][j]for i in C])for a in (0,1)for j in C):continue
    d=tuple(tuple(next(iter(M[i][a][i])) for i in C)for a in (0,1))
    B[d]+=1
 assert len(B)==6 and sum(B.values())==9468
 assert all(min(len(set(u)),len(set(v)))==1 for u,v in B)
 print('Diagonal choices, table count',len(B),sum(B.values()))

def example():
 from pathlib import Path
 from itertools import combinations_with_replacement as cr
 H={}
 for line in Path(__file__).with_name('seventeen.txt').read_text().splitlines():
    t,n,s=line.split()
    assert len(s)==27 and set(s)<={'0','1'} and s.count('1')==int(n)
    g=tuple(map(int,t))
    H[g]={x for x,b in zip(product(C,repeat=3),s) if b=='1'}
    for i in C:
        for u in I:
            assert sum(u[:i]+(k,)+u[i:] in H[g] for k in C) in (1,2)
 assert set(H)==set(cr(C,3))and len(H[0,1,2])==17
 for g in cr(C,4):
    for x in product(C,repeat=4):
        assert any(tuple(v) not in H[tuple(u)] for t in combinations(zip(g,x),3) for u,v in [zip(*t)])
 p=sum(len(H[tuple(sorted(g))]) for g in product(C,repeat=3))
 print('All lines and quadruples passed. Uniform group density',p,'/729')
 assert 9*p<5*729

if __name__=='__main__':
 if not __debug__:raise RuntimeError('Enable assertions')
 solve()
 example()
