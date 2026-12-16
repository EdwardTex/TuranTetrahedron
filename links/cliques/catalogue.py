"""Test two rooted patterns on the project catalogue, zero-based labels."""
from collections import Counter
from pathlib import Path
from itertools import combinations,permutations
import sys

def count(n,H):
    V=set(range(n))
    # For each unordered root pair scan all leaf pairs inducing a shared nonedge.
    stats=Counter()
    for x,t in combinations(range(n),2):
        def compatible(a,b):
            return all((x,i,j) in H and (t,i,j) in H for i in a for j in b)
        def uniform(a,b):
            return len({(*a,j) in H for j in b})==1
        pairs=[a for a in combinations(sorted(V-{x,t}),2)
               if (x,*a) not in H and (t,*a) not in H
               and len({(x,t,i) in H for i in a})==1]
        yes=[a for a in pairs if (x,t,a[0]) in H]
        no=[a for a in pairs if a not in yes]
        near={a:[b for b in no if compatible(a,b)]for a in pairs}
        for a in yes:
            for b,c in combinations(near[a],2):
                if c in near[b]:
                    stats["A0"]+=1
                    if all(uniform(e,f) for e,f in permutations([a,b,c],2)):
                        stats["A"]+=1
        def clique(k,S):
            if k==1:
                return len(S)
            return sum(clique(k-1,[b for b in S[i+1:] if b in near[a]])
                       for i,a in enumerate(S) if len(S)-i>=k)
        stats["B"]+=clique(5,no)
    return stats

if __name__=='__main__':
    total=Counter()
    print("order classes relaxed-A A B")
    for n,size,edges in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138],
                            [1,3,7,14,23,36,54,75,102,136,174]):
        rows=(Path(sys.argv[1])/f"{n}.dat").read_text().splitlines()
        assert len(rows)==size
        freq=Counter()
        for i,row in enumerate(rows):
            H={p for t in row.split() for p in permutations(int(x,16) for x in t)}
            assert len(H)==6*edges and all(len(set(t))==3 and max(t)<n for t in H)
            assert not any(all(t in H for t in combinations(Q,3))for Q in combinations(range(n),4))
            stats=count(n,H)
            assert stats['A']==stats['B']==0, (n,i,stats)
            freq.update(stats)
        print(n,size,freq["A0"],freq["A"],freq["B"])
        total.update(freq)
    assert total["A0"]==1399
    print("PASS 218 representatives")
