"""Five-position shadow inequality. Exhaustive integer check, no SDP dependencies."""
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
import sys

V = range(5)
P = list(combinations(V,2))
T = list(combinations(V,3))
def mask(A, subsets):
    return sum(1 << A.index(tuple(sorted(t))) for t in subsets)
def paired(t):
    return mask(P,combinations(t,2))
need = [paired(t) for t in T]
tetra = [mask(T,combinations(t,3)) for t in combinations(V,4)]
def bits(k, i):
    return (k >> i) & 1

def score(k):
    a,b,c,d,e,f,g,h,i,j = [bits(k,s) for s in range(10)]
    A,B,C,D,E,F,G,H,I,J = [bits(k,s) for s in range(10,20)]
    # Root 0, tester on 012 and derivative on 034.
    K = (a+b-2*a*b)*e + 2*A
    R = 5*F-c*d-(c+d)*j
    def flag(t,r,p,q):
        return (p, (2*(t==2)+(r==2))*p,
                2*(t==2 and r==0)*q+(2-(t==3 and r==1))*p,
                (t==1)+(t==2 and r==0)-(r==1)+(r==2))
    u = flag(c+f+h,B+D+G,G-D,c-f)
    v = flag(d+g+i,C+E+H,H-E,d-g)
    return (36*K*R + 84*(1-a)*b*e*u[0]*v[0]
            + 63*a*b*e*(1-A)*u[1]*v[1]
            + A*(33*u[2]*v[2]+8*u[3]*v[3]))

def relabel(s):
    return [P.index(tuple(sorted(s[i] for i in t))) for t in P] + [
        10+T.index(tuple(sorted(s[i] for i in t))) for t in T]
orders = [relabel(s) for s in permutations(V)]
def orbit(k):
    return Counter(sum(bits(k,i)<<j for j,i in enumerate(o)) for o in orders)

def verify():
    legal = set()
    seven = set()
    for f in range(1024):
        if any(f&t==t for t in tetra):
            continue
        assert f.bit_count()<=7
        if f.bit_count()==7:
            seven.add((f<<10)+1023)
            continue
        req=0
        for j in range(10):
            if bits(f,j):
                req |= need[j]
        for m in range(1024):
            if m&req==req:
                legal.add((f<<10)+m)
    t5 = (1023-mask(T,[(0,1,2),(0,1,3),(2,3,4)]))<<10 | 1023
    assert seven==set(orbit(t5))
    print("T5 labellings",len(seven),"sum with complete support",sum(map(score,seven)))
    covered=set()
    groups=[]
    tight=0
    for k in sorted(legal):
        if k in covered:
            continue
        block=orbit(k)
        assert len(set(block.values()))==1 and not covered.intersection(block)
        covered.update(block)
        groups.append(sorted(block))
        z=sum(map(score,block))
        assert z<=0,(k,z)
        tight+=z==0
    assert covered==legal and len(groups)==131
    print("PASS",len(legal),"labelled pairs, 131 orbits,",tight,"with zero sum")
    return groups

if __name__=='__main__':
    gs=verify()
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('w') as f:
            print("import Five\nopen Five",file=f)
            for i,g in enumerate(gs):
                print(f"def g{i} : List Nat := {g}",file=f)
                print(f"theorem check{i} : ok g{i} = true := by decide +kernel",file=f)
            print("theorem checked : ["+", ".join("ok g"+str(i) for i in range(len(gs)))+"].all id = true := by",file=f)
            print("  simp only ["+", ".join("check"+str(i) for i in range(len(gs)))+"]",file=f)
            print("  rfl\n#print axioms checked",file=f)
