"""Lower bounds, with the two small seven-point corrections taken adversely."""
from pathlib import Path
import sys,struct,hashlib
if not __debug__:raise RuntimeError
S=10**35
T=6145060058718480382347043902
def generate(slacks,masks,out):
   B={int(i):(int(m),int(l),int(h))for i,m,l,h in map(str.split,open('joint.tsv'))}
   cnt=outside=0
   with open(masks,'rb') as f,open(out,'w') as g:
    for i,row in enumerate(open(slacks)):
        m,=struct.unpack('<Q',f.read(8))
        assert m<2**35
        l,h=map(int,row.split())
        a=557460049*h-10**9*l+T*m.bit_count()
        b=10**9*(h-l)+35*T
        assert 248*S<b<627*S
        cnt+=1
        if 9*a>5*b:
            assert B.pop(i)==(m,l,h)
            continue
        outside+=1
        lo=(557459*b-10**6*a-1105*S)*10**6//(471*S)
        assert lo>=1730000000
        if lo<42000000000:print(m,lo,file=g)
    assert not f.read() and not B and cnt==1295600 and outside==1292511
   print('checked',cnt,'outside',outside,'discounted',len(open(out).readlines()))
if __name__=='__main__':generate(*sys.argv[1:])
