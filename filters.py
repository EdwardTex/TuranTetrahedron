from itertools import combinations as comb, permutations
import numpy as np
T = list(comb(range(7),3))
# The first component is a four-root triple mask. Each set lists accepted
# six-bit link patterns in lexicographic root-pair order.
RULES = [
 (1,{4,13,14,16,19,23,26,29,32,35,39,41,46,57,58}),
 (3,{12,18,32,38,44,50,56}),
 (3,{10,13,19,20,32,38,56})
]

def project(bits, coords):
    return sum(((bits >> i)&1)<<j for j,i in enumerate(coords))

def prepare():
    pair=list(comb(range(4),2))
    triple=list(comb(range(4),3))
    t=np.full((16,64),-1,dtype=np.int64)
    for r in range(16):
        target=(1<<r.bit_count())-1
        for p in permutations(range(4)):
            def coords(ls):
                return [ls.index(tuple(sorted(p[i] for i in e))) for e in ls]
            if project(r,coords(triple))!=target: continue
            inds=coords(pair)
            for link in range(64):
                h=project(link,inds)
                good=sum(1<<j for j,(k,X) in enumerate(RULES) if target==k and h in X)
                assert t[r,link] in (-1,good), 'dependence on root orientation'
                t[r,link]=good
    assert (t>=0).all()
    pos=[]
    for R in comb(range(7),4):
        rest=tuple(sorted(set(range(7))-set(R)))
        def pack(lst):
            ids=[T.index(tuple(sorted(e))) for e in lst]
            assert ids==sorted(ids)
            return sum(1<<i for i in ids)
        pos.append([pack(comb(R,3)),*[pack([(i,j,x) for i,j in comb(R,2)]) for x in rest],pack([rest])])
    return np.array(pos,dtype=np.int64), t

def direct(g):
    # Average over all admissible ordered labellings of each root set.
    def mask(edges):
        return sum(((g>>T.index(tuple(sorted(e))))&1)<<i for i,e in enumerate(edges))
    counts=np.zeros((3,2),dtype=np.int64)
    for r in permutations(range(7),4):
        rest=sorted(set(range(7))-set(r))
        k=mask(comb(r,3))
        links=[mask((i,j,x) for i,j in comb(r,2)) for x in rest]
        for j,(c,X) in enumerate(RULES):
            if k==c and all(x in X for x in links):
                counts[j]+=(mask([rest]),1)
    aut=np.array([[6],[4],[4]])
    assert (counts%aut==0).all()
    return counts//aut
