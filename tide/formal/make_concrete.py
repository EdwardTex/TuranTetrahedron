"""Pack the Tide factors and flag maps for Lean's Concrete.lean and the C++ audit.
Usage in formal/: python3 make_concrete.py [path-to-directory-containing-witness.py]
"""
import hashlib
import os
from pathlib import Path
import struct
import sys

assert __debug__
output = Path("concrete.bin").resolve()
source = Path(sys.argv[1] if len(sys.argv) > 1 else "..").resolve()
os.chdir(source)
sys.path.insert(0, str(source))
import witness as W

assert W.L == 557263529 and W.M == 200000000 and W.D == 10**9
assert len(W.proof["filters"]) == 16
# Each cell is an unsigned 64-bit word. Signed payloads are biased by 2**63.
bias = 1 << 63
cells = [100 * x[2] for x in W.proof["filters"]]
assert min(cells) > 0
for n, coeff in [(4, W.alpha), (5, W.beta)]:
    _, ids = W.flags(n,1,0)
    cells.extend(bias + (coeff[ids[i]] if i in ids else 0) for i in range(1 << len(W.U[n])))
valid5 = W.flags(5,0,0)[1]
cells.extend(W.select(i) if i in valid5 else 0 for i in range(1024))
assert len(cells) == 2080
cells.extend([0] * (4300*5))
row = 0
for (b,g),(k,d,pos,off) in W.factors.items():
    r,n,types = W.blocks[b]
    t = len(W.U[r])
    assert g in types
    col = W.flags(n,r,g)[1]
    lookup = len(cells)
    cells.extend(col.get(g+(x<<t),0) for x in range(1 << (len(W.U[n])-t)))
    for j in range(k):
        at = 2080 + 5*row
        cells[at:at+5] = [b, g, 1<<t, lookup, len(cells)]
        # Each factor row is a separate Gram or curvature atom.
        x = struct.unpack_from(f"<{d}q", W.base, pos+j*d*8)
        y = struct.unpack_from(f"<{d}q", W.delta, off+j*d*8)
        cells.extend(bias+10*a+c for a,c in zip(x,y,strict=True))
        row += 1
assert row == 4300
with output.open("wb") as f:
    for i in range(0,len(cells),8192):
        part = cells[i:i+8192]
        f.write(struct.pack(f"<{len(part)}Q",*part))
print(len(cells), "words;", row, "factor rows;", "sha256", hashlib.sha256(output.read_bytes()).hexdigest())
# Auxiliaries for native evaluation. A cell consists of ten base-90 bytes.
# The last 7*1024 records give (rank,dimension,lookup,factor start) by root.
assert len(cells)==2578636
cells += [0] * (4*7*1024)
for i in range(4300):
    j=2080+5*i
    b,g,radix,lookup,start=cells[j:j+5]
    r,n,_=W.blocks[b]
    k,d,_,_=W.factors[b,g]
    h=2578636+4*(1024*b+g)
    if not cells[h]:
        cells[h:h+4]=[k,d,lookup,start]
def encoded(x):
    a=bytearray()
    for _ in range(10):
        x,r=divmod(x,90)
        a.append(33+r)
    assert x==0
    return a
with output.with_name('score.dat').open('wb') as f:
    for i in range(0,len(cells),8192):
        f.write(b''.join(encoded(x) for x in cells[i:i+8192]))
