from itertools import combinations
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("enable assertions")
V=range(7)
H={tuple(sorted(map(int,t))) for t in (Path(sys.argv[1])/'7.dat').read_text().splitlines()[0].split()}
A={(0,2,4),(0,2,6)}
D={(0,2,3),(0,2,5)}
assert D<=H and not H&A
G=(H-D)|A
def old(X):
    assert len(X)==23
    assert not any(set(combinations(Z,3))<=X for Z in combinations(V,4))
    return {Z for Z in combinations(V,5) if len(set(combinations(Z,3))&X)==7}
def charged(X,add):
    return {Z for Y in add for Z in old(X) if set(Y)<=set(Z)
            and all(tuple(sorted((*p,x))) in X for p in combinations(Y,2)for x in set(Z)-set(Y))}
for X,Y,add in [(H,G,A),(G,H,D)]:
    before,after=old(X),old(Y)
    force=charged(X,add)
    assert len(force)==2 and force<=before-after
    print(len(before),len(after),'forced',sorted(force),'lost',sorted(before-after))
