"""Discrete cross-checks for the four-letter and link arguments."""
from itertools import product, combinations, combinations_with_replacement
from pathlib import Path
from runpy import run_path
from collections import Counter

def digraphs():
    V=range(4)
    edges=list(combinations(V,2))
    counts=Counter()
    for code in product([-1,0,1],repeat=6):
        D={(i,j) if bit==1 else (j,i) for bit,(i,j) in zip(code,edges) if bit}
        if len({x for x,y in D})<4:
            continue
        assert len(D)>=4
        if len(D)==4:
            f=dict(D)
            lengths={k for k in (3,4) for v in V if iterate(f,v,k)==v}
            assert lengths in [{3},{4}]
            counts['cycle'+str(min(lengths))]+=1
        if len(D)==5:
            assert max(Counter(i for i,j in D).values())>=2
            for i,j in set(edges)-D-{(y,x) for x,y in D}:
                for v in (i,j):
                    if sum(a==v for a,b in D)==2:
                        assert all(sum(a==u and b!=v for a,b in D)==1
                                   for u in V if u!=v)
            counts['one blank']+=1
        if len(D)==6:
            counts['complete']+=1
    print('full-arrow possibilities with no sinks',sorted(counts.items()))

def iterate(f,x,k):
    for _ in range(k):
        x=f[x]
    return x

def classic(a,b,c):
    return len({a,b,c})==3 or any(x==y and (z-x)%3==1
              for x,y,z in ((a,b,c),(b,c,a),(c,a,b)))

def link():
    # Two states for each of A,B,C with arbitrary binary link entries,
    # including diagonal entries. Set the degree as each row closes.
    V=range(6)
    J=[[0]*6 for _ in V]
    def d(i): return (2,4,4)[i//2]
    feasible=0
    def rec(i):
        nonlocal feasible
        if i==6:
            for x,y,z in combinations_with_replacement(V,3):
                if J[x][y] and J[y][z] and J[z][x] and classic(x//2,y//2,z//2):
                    return
            feasible+=1
            assert all(J[x][y]==classic(0,x//2,y//2) for x,y in product(V,repeat=2))
            return
        n=d(i)-sum(J[i][:i])
        if n<0: return
        for taken in combinations(range(i,6),n):
            for j in range(i,6):
                J[i][j]=J[j][i]=int(j in taken)
            rec(i+1)
    rec(0)
    assert feasible==1
    print('links on two states per class with degrees (2,4,4):',feasible)

def overlap():
    # Two balanced triangles abc, ade sharing a with a->b and a->d.
    known={}
    for T in [(0,1,2),(0,3,4)]:
        for t in combinations_with_replacement(range(3),3):
            known[tuple(T[i] for i in t)]=classic(*t)
    unknown=sorted(set(combinations_with_replacement(range(5),3))-known.keys())
    def triples(t):return list(combinations(t,3))
    ok=0
    for mask in product([0,1],repeat=len(unknown)):
        H={**known,**dict(zip(unknown,mask))}
        if any(all(H[e] for e in triples(t)) for t in combinations_with_replacement(range(5),4)):
            continue
        def h(i,j): return sum(H[tuple(sorted((i,j,k)))] for k in range(3))
        if not all(h(0,j)+h(3,j)+h(4,j)==5 for j in range(3)):continue
        ok+=1
        assert all(h(i,j)==h(i-2,j) for i in (3,4) for j in range(3))
    assert ok
    print('five-label binary completions passing the first triangle test:',ok)

if __name__=='__main__':
    digraphs()
    link()
    overlap()
    run_path(str(Path(__file__).resolve().parents[1]/'plane'/'replay.py'))['spectral']()
