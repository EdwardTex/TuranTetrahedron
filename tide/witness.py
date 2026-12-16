"""Rebuild one extremal row directly from the paper using only Python integers.
Run from this directory with Python >= 3.10. No catalogue or C++ dependency.
"""
import json, lzma, re, struct
from functools import cache
from itertools import combinations as choose, permutations
from math import comb
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
def read(n):
    return Path(n).read_text()
D, M, L = 10**9, 200000000, int(read("threshold"))
base = lzma.decompress(Path("upstream/verifier/certs/step3_exact.bin.xz").read_bytes())
delta = lzma.decompress(Path("delta.xz").read_bytes())
proof = json.loads(read("proof.json"))
assert struct.unpack_from("<q", base)[0] * 10 == M
assert not any(json.loads(read("branch.json")))
t0, *params = struct.unpack_from("<134q", base, 40)
assert t0 == 0
alpha = [100*v for v in params[:7]]
beta = [100*(a-b+s)+d for a,b,s,d in zip(params[7:70], params[70:], proof['z'],
                                         struct.unpack_from("<63q", delta), strict=True)]
U = [tuple((a,b,c) for c in range(n) for a,b in choose(range(c),2)) for n in range(8)]

def mask(p, edges):
    return sum((frozenset(p[i] for i in t) in edges) << j for j,t in enumerate(U[len(p)]))
def family(n, m):
    return {frozenset(t) for i,t in enumerate(U[n]) if m >> i & 1}
def free(n, E):
    return all(not all(frozenset(t) in E for t in choose(q,3)) for q in choose(range(n),4))
@cache
def flags(n, r, root):
    # For n=6 all flags have five roots, so we need at most 1024 extensions.
    keys = {}
    for e in range(1 << (len(U[n])-len(U[r]))):
        m = root + (e << len(U[r]))
        E = family(n,m)
        if free(n,E):
            keys[m] = min(mask(tuple(range(r))+p,E) for p in permutations(range(r,n)))
    reps = sorted(set(keys.values()))
    return reps,{k:reps.index(v) for k,v in keys.items()}

four = flags(4,0,0)[0]
five = flags(5,0,0)[0]
assert four == [0,1,3,7] and len(five) == 23
blocks = [(0,3,[0]), (2,4,[0]), (4,5,four), (1,4,[0]), (3,5,[0,1]),
          (5,6,five), (4,5,four)]
pos, off = 1112, 63*8
factors = {}
for b,(r,n,types) in enumerate(blocks):
    for g in types:
        k,d = struct.unpack_from("<ii",base,pos)
        pos += 8
        assert len(flags(n,r,g)[0]) == d
        factors[b,g] = k,d,pos,off
        pos += 8*k*d
        off += 8*k*d
assert len(factors)==36 and pos==len(base) and off==len(delta)
@cache
def column(b,g,i):
    k,d,p,o = factors[b,g]
    def get(buf,j):
        return struct.unpack_from("<q",buf,j)[0]
    return [10*get(base,p+8*j)+get(delta,o+8*j) for j in range(i,k*d,d)]
@cache
def pair(b,g,i,j):
    return sum(a*c for a,c in zip(column(b,g,i),column(b,g,j),strict=True))

@cache
def select(m):
    E = family(5,m)
    t = (m & 15).bit_count()
    possible = []
    for p in permutations(range(4)):
        if mask(p,E) == four[t]:
            j = flags(5,4,four[t])[1][mask(p+(4,),E)]
            possible.append(sum(1<<i for i,(u,l,_) in enumerate(proof["filters"]) if t==u and j in l))
    assert len(set(possible)) == 1
    return possible[0]

def compute(m):
    E = family(7,m)
    assert m < (1<<35) and free(7,E)
    @cache
    def get(p):
        return mask(p,E)
    a = b = 0
    for p in permutations(range(7)):
        edge = get(p[4:])
        a += M*M*edge
        b -= M*M
        for j,(r,n,types) in enumerate(blocks):
            g = get(p[:r])
            if g not in types:
                continue
            ids = flags(n,r,g)[1]
            x = ids[get(p[:n])]
            y = ids[get(p[:r]+p[n:2*n-r])]
            dot = pair(j,g,x,y)
            if j == 6:
                a -= edge*dot
                b += dot
            else:
                a += dot
        u = alpha[flags(4,1,0)[1][get(p[:4])]]
        v = beta[flags(5,1,0)[1][get(p[:5])]]
        a += u*(edge-get(p[:1]+p[4:6]))+v*get(p[:1]+p[5:])
        b -= v
        hits = select(get(p[:5])) & select(get(p[:4]+p[5:6])) & select(get(p[:4]+p[6:]))
        while hits:
            bit = hits & -hits
            val = 100*proof["filters"][bit.bit_length()-1][2]
            a -= edge*val
            b += val
            hits -= bit
    assert (D*a+L*b)%2 == (D*a+D*b)%2 == 0
    return -(D*a+L*b)//2, -(D*a+D*b)//2
if __name__ == "__main__":
    m = int(read("witness.mask"))
    l,h = compute(m)
    def expected(name):
        return int(re.search(r"def "+name+r" : Int := (\d+)",read("Check.lean"))[1])
    assert 0 < l < h and (l,h)==(expected("lowSlack"),expected("highSlack"))
    root = Fraction(L*h-D*l,D*(h-l))
    assert root == Fraction(expected("p"),expected("r"))
    print("Independent witness PASS",m,l,h,root)
