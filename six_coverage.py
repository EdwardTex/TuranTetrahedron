"""Independent six-vertex coverage test by complete labeled enumeration."""
from itertools import combinations, permutations
import numpy as np

def check(reps):
    T=list(combinations(range(6),3))
    masks=np.arange(1<<20,dtype=np.int64)
    good=np.ones(len(masks),bool)
    for four in combinations(range(6),4):
        h=sum(1<<T.index(e) for e in combinations(four,3))
        good &= (masks & h)!=h
    reps=np.asarray(reps,dtype=np.int64)
    covered=np.zeros(len(masks),bool)
    for p in permutations(range(6)):
        lab=sum(((reps>>j)&1)<<T.index(tuple(sorted(p[i] for i in e))) for j,e in enumerate(T))
        covered[lab]=True
    assert np.array_equal(good,covered)
    print('six vertices: covered',int(good.sum()),'labeled tetrahedron-free graphs by',len(reps),'representatives')
