"""Local obstruction from pairs of labels. Masses need not sum to one."""
from fractions import Fraction as F
from itertools import combinations

for k in (13,14):
    O=list(range(k))
    M=list(map(frozenset,combinations(O,2)))
    # Check the extremal intersecting families from the star/triangle proof.
    w=F(12,13) if k==13 else F(1)
    q=k*w
    m=len(M)
    e=sum(x.isdisjoint(y) for x in M for y in M)
    b=w*sum(i not in x for i in O for x in M)
    assert not any(i in x and i in y and x.isdisjoint(y)
                   for i in O for x,y in combinations(M,2))
    s=max(k-1,3)
    assert s<=q and q*m-b==q*s
    alpha=max([q,3+w*(k-3)]+[n+w*(k-n-1) for n in range(1,k)])
    assert (alpha==q)==(k==14)
    gap=e-3*b+F(2,3)*q*(m-q)-F(5,9)*(m-q)**2
    assert gap==(22 if k==13 else F(1393,9))
    print(f"k={k}, clique={k//2}, q={q}, alpha(M)={s}, alpha(O+M)={alpha}, excess={gap}")
