from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys
assert __debug__
records = iter(Path(__file__).with_name('attained.txt').read_text().splitlines())
out = []
for n,amt,faces in zip(range(3,14),[1,1,1,1,4,6,2,20,40,4,138],
                       [1,3,7,14,23,36,54,75,102,136,174]):
    graphs=(Path(sys.argv[1])/f'{n}.dat').read_text().splitlines()
    assert len(graphs)==amt
    V=range(n)
    C=Counter()
    for j,row in enumerate(graphs):
        H={tuple(sorted(int(x,16)for x in s)) for s in row.split()}
        assert len(H)==faces and all(len(set(t))==3 and max(t)<n for t in H)
        assert not any(all(t in H for t in combinations(q,3)) for q in combinations(V,4))
        m,k,*masks=map(int,next(records).split())
        assert (n,j)==(m,k) and len(masks)==n
        O=[{y for y in V if a>>y&1} for a in masks]
        I=[{y for y in V if x in O[y]} for x in V]
        M=[set(V)-O[x]-I[x] for x in V]
        gap=int((n,j)==(7,3))
        assert all(x in M[x] and not O[x]&I[x] for x in V)
        assert all(n//3<=len(s)<=(n+2)//3 for s in O+(M if not gap else []))
        assert sum(map(len,O))+gap==n*n//3
        B={z for x,y,z in permutations(V,3)
           if y in O[x] and x in M[z] and y in M[z] and tuple(sorted((x,y,z))) not in H}
        assert len(B)<=2
        assert sum(len(M[x])-len(M[y]) for y in B for x in M[y]-B)==-3*gap
        score=kept=0
        for t in combinations(V,3):
            arcs=[(x,y,z) for x,y,z in permutations(t) if y in O[x]]
            if len(arcs)==1:
                x,y,z=arcs[0]
                allow=not (I[x]&O[y]&O[z])
                assert len(B&set(t))==1 and allow==(z not in B)
                score+=1
                kept+=allow
            else:
                allow=len(arcs)>=2 and all(len(O[x]&set(t))<=1 for x in t)
            assert allow==(t in H)
        assert 3*kept+3*gap==2*score
        A=sum(map(len,O))
        k=n//3
        J=sum((len(r)-k)*(len(r)-k-1) for r in M)
        assert J==2*gap
        assert 6*len(H)+3*A+3*sum(len(r)**2 for r in O)+sum(len(r)**2 for r in M)==n**3-6*gap
        assert 6*len(H)==n**3-(2*k+4)*(n*n//3)-(2*k+1)*n*n+4*n*k*(k+1)
        C[score,kept]+=1
        bits=[sum(1<<(n*y+z)for x,y,z in H if x==i)for i in V]
        out.append(f'({n}, {j}, {sum(1<<x for x in B)}, #{masks}, #{bits})')
    print('n',n,'(single, kept):',dict(sorted(C.items())))
assert not list(records)
Path(sys.argv[2]).write_text('import Catalogue\nopen Valve\nset_option maxHeartbeats 5000000\n'+
 'def data : List (Nat × Nat × Nat × Array Nat × Array Nat) := [\n'+',\n'.join(out)+
 ']\ntheorem verified : batch data = true := by native_decide\n#print axioms verified\n')
