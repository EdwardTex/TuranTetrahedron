"""Check orientations on the original graphs, two-colour the links, emit Lean tests."""
from itertools import combinations, permutations
from pathlib import Path
from collections import Counter

def mask(S):
    return sum(1 << j for j in S)

def verify(n, i, b, *O):
    V = range(n)
    assert len(O)==n and all(0<=o<2**n for o in O)
    assert 0<=b<2**n and b.bit_count()<=1
    H = set()
    for t in graphs[n][i].split():
        H.update(permutations(int(x,16) for x in t))
    assert not any(all(t in H for t in combinations(s,3)) for s in combinations(V,4))
    C, G = [], []
    for x in V:
        out = {y for y in V if O[x]>>y&1}
        inc = {y for y in V if O[y]>>x&1}
        assert x not in out and out.isdisjoint(inc) and n//3<=len(out)<=(n+2)//3
        assert all((x,y,z) not in H for y,z in combinations(out,2))
        S = [y for y in V if x!=y and y not in inc and not b>>y&1]
        col = {}
        for y in S:
            if y in col:
                continue
            col[y] = 0
            stack = [y]
            while stack:
                z = stack.pop()
                for w in S:
                    if (x,z,w) not in H:
                        continue
                    if w not in col:
                        col[w] = 1-col[z]
                        stack.append(w)
                    assert col[w]!=col[z]
        C.append(mask(y for y in S if col[y]))
        G.append(mask(n*y+z for a,y,z in H if a==x))
    return C,G

if __name__ == "__main__":
    graphs = {n:Path(f"{n}.dat").read_text().splitlines() for n in range(3,14)}
    idx = [(n,i) for n,L in graphs.items() for i in range(len(L))]
    cert = [list(map(int,s.split()))for s in Path("out.txt").read_text().splitlines()]
    assert [(r[0],r[1])for r in cert]==idx and len(cert)==218
    counts = Counter()
    with open("Witnesses.lean","w") as f,open("bipartite.txt","w") as out:
        print("import Bipartite\nopen Bipartite\nset_option maxHeartbeats 5000000",file=f)
        for n,i,b,*O in cert:
            C,G = verify(n,i,b,*O)
            print(n,i,b,*O,*C,file=out)
            print(f"theorem g{n}_{i} : check {n} {b} {O} {C} {G} = true := by decide +kernel",file=f)
            counts[n,bool(b)]+=1
        print("#print axioms g13_137",file=f)
    print("n   no exception   one exception")
    for n in graphs:
        print(n,counts[n,False],counts[n,True])
    print("PASS all 218 certificates")
