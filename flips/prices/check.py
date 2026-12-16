"""Check both tables independently using integer arithmetic and all label supports."""
from ast import literal_eval
from itertools import combinations, product
from pathlib import Path

V = range(11)
M = [42, 1925, 234, 981, 1000, 917, 1372, 1086, 1402, 1082, 1986]
def H(i, j, k):
    return (M[(j-i) % 11] >> ((k-i) % 11)) & 1

def read(name):
    raw = Path(__file__).with_name("Certificate.lean").read_text()
    return literal_eval(raw.split("def "+name+" : List (List Nat) := ")[1].split("\ndef ")[0])

rows, second = read("rows"), read("second")
def price(i, j, k, t):
    a, b, c = (i-j) % 11, (k-j) % 11, (t-j) % 11
    w = rows[a][b] >> (6*c) & 63
    return w//10, w%10, second[a][b] >> (3*c) & 7

def supports(y):
    for m in range(12):
        for S in combinations(V, m):
            if not any(H(y,a,b) for a,b in combinations(S,2)):
                yield S

def verify(p):
    for i,j,k in product(V,repeat=3):
        assert H(i,j,k) == H(j,i,k) == H(j,k,i)
        regular = not (H(i,j,j) or H(j,k,k) or H(k,i,i))
        expected = (0,0,0) if H(i,j,k) else (3,9,5 if regular else 0)
        got = [0,0,0]
        for t in V:
            w = p(i,j,k,t)
            assert all(isinstance(x,int) and x >= 0 for x in w)
            assert w == p(j,k,i,t)
            blocked = all(H(t,x,y) for x,y in combinations((i,j,k),2))
            if any(w):
                assert not H(i,j,k) and blocked and t not in (i,j,k)
            assert not (blocked and H(i,j,k))
            for r in range(3):
                got[r] += w[r]
        assert tuple(got) == expected
    tested = 0
    peak = [0]*5
    for y in V:
        S = list(supports(y))
        assert len(S) == 58
        for x,t in product(V,repeat=2):
            if not H(x,y,t):
                continue
            for s in S:
                poly = [0,0,0,0,0]
                for z in s:
                    a,b = (0,1) if H(y,z,z) else (1,3-(x,y,t).count(z))
                    for i,j in [(x,t),(t,x)]:
                        c,d,w = p(i,y,z,j)
                        poly[0] += a*c
                        poly[1] += a*d+b*c
                        poly[2] += b*d
                        poly[3] += w
                        if z != i and z != y:
                            poly[4] += w
                assert all(c <= k for c,k in zip(poly,[3,17,24,5,4]))
                peak = list(map(max,peak,poly))
                tested += 1
    print("Supports per head 58. Face/support cases",tested,"column maxima",peak)

def sharp(m):
    # Vertices numbered by label*m + copy index.
    x,y = 0,1
    Z = set(range(2,m)) | set(range(2*m,3*m)) | set(range(9*m,10*m)) | {8*m}
    out = {x:{y},y:Z,**{z:{x} for z in Z}}
    def h(a,b,c):
        return H(a//m,b//m,c//m)
    for a,T in out.items():
        assert all(a not in out[b] for b in T)
        assert all(not h(a,b,c) for b,c in combinations(T,2))
    deleted = [t for t in range(2,11*m) if h(x,y,t)]
    assert len(Z) == 3*m-1 and len(deleted) == 3*m
    assert not Z.intersection(deleted)
    # New tetrahedra must contain xy and two members of Z.
    assert all(not h(y,b,c) for b,c in combinations(Z,2))
    print("m",m,"insert",len(Z),"delete",len(deleted))

if __name__ == "__main__":
    verify(price)
    for m in (3,4,11,50):
        sharp(m)
