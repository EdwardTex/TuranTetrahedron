"""Exact fixed-background obstruction independent of the correction size."""
from fractions import Fraction
from itertools import combinations as comb, permutations
from collections import Counter
import numpy as np
def check(data,D,proof):
    t=Fraction(proof['target'])
    assert 0<t<1
    num,den=t.numerator,t.denominator
    masses={int(k):v for k,v in proof['masses'].items()}
    assert masses and all(type(v)==int and v>0 for v in masses.values())
    # Only use rows present in this run of the tetrahedron-free oracle.
    ids=np.array(sorted(masses),dtype=np.int64)
    vals=dict(data[np.isin(data[:,0],ids)].tolist())
    assert set(vals)==set(masses)
    T=list(comb(range(7),3))
    def edge(g,xyz):
        return (g>>T.index(tuple(sorted(xyz))))&1
    residual=Counter()
    for g,w in masses.items():
        for S in comb(range(7),5):
            u,v=set(range(7))-set(S)
            for i in S:
                root=min(sum(edge(g,e)<<j for j,e in enumerate(comb((i,)+p,3)))
                        for p in permutations(set(S)-{i}))
                residual[root]+=w*(den*edge(g,(i,u,v))-num)
    base=105*sum(w*(den*vals[g]-num*D) for g,w in masses.items())
    loss=D*sum(abs(s) for s in residual.values())
    assert loss==0 and base>0
    print('fixed-background lower witness',t,'rows',len(masses),'all 90 residuals vanish, strict surplus verified')
    return t
