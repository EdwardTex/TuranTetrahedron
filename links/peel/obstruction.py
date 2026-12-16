"""Check the first stalled choice in the stored enumeration order."""
from pathlib import Path
import sys
from itertools import combinations
assert __debug__
row=(Path(sys.argv[1])/'11.dat').read_text().splitlines()[24]
H=[{int(i,16) for i in t} for t in row.split()]
V=set(range(11))-{1}
R={i:{j for j in V-{i} if {1,i,j} not in H} for i in V}
def check(A,B,order):
    assert len(A)==len(B)==3 and not A&B
    S=A|B
    for C in A,B:
        assert all(R[i]&S==C-{i} for i in C)
    for i in order:
        assert i in V-S and len(R[i]&S)>=2
        S.add(i)
    T=V-A-B
    d=max(2*len(U)-len({frozenset([i,j]) for i in U for j in R[i]})
          for m in range(len(T)+1) for U in combinations(T,m))
    assert all(len(R[i]&S)<2 for i in V-S)
    return V-S,d
assert check({0,3,10},{2,4,9},[6,7])==({5,8},1)
assert R[5]=={0,8} and R[8]=={0,5}
assert check({0,5,8},{2,4,6},[3,7,9,10])==(set(),0)
print('11 vertices, graph 24, root 1: exact matching deficits 1 and 0')
