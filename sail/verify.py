"""Run inside the pinned upstream verifier directory after generating its catalog."""
import ctypes as ct
from fractions import Fraction
import hashlib, json, lzma, os, struct, subprocess, sys, time
from itertools import combinations as choose, permutations
from pathlib import Path
import numpy as np
if not __debug__: raise RuntimeError("Python assertions required")
start=time.monotonic()
here=Path(__file__).resolve().parent
proof=json.loads((here/'proof.json').read_bytes())
S,D=proof['scale'],proof['den']
L,H,T=proof['low'],proof['high'],proof['barrier']
assert (S,D,L,H,T)==(400000000000000,10**9,557463656,10**9,557463710)
assert all(type(i) is int for i in (S,D,L,H,T))
N=1295600
src=Path('certs/step3_exact.bin.xz').read_bytes()
assert hashlib.sha256(src).hexdigest()=='12dd296b07facfe75086efdb339c000738271bb9ea0898c0469aa6e607bc433b'
orig=lzma.decompress(src)
assert struct.unpack_from('<q',orig)[0]**2==S
R=10
cert=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here
L=int((cert/'threshold').read_text())
assert 555555556<=L<557463656
delta=lzma.decompress((cert/'delta.xz').read_bytes())
dz=struct.unpack_from('<63q',delta)
z=[v*R**2+u for v,u in zip(proof['z'],dz,strict=True)]
header=[v*R**2 for v in struct.unpack_from('<134q',orig,40)]
for i,h in enumerate(z):
    header[8+i]+=max(h,0)
    header[71+i]+=max(-h,0)
assert min(header[8:])>=0
blocks=[]
at=1112
k=504
for i in range(36):
 r,d=struct.unpack_from('<ii',orig,at)
 blocks.append(orig[at:at+8])
 at+=8
 f=np.frombuffer(orig,'<i8',r*d,at)
 g=np.frombuffer(delta,'<i8',r*d,k)
 assert np.all((f > -10**10) & (f < 10**10)) and np.all((g > -10**10) & (g < 10**10))
 blocks.append((f*R+g).astype('<i8').tobytes())
 at+=8*r*d
 k+=8*r*d
assert k==len(delta)and at==len(orig)
body=struct.pack('<134q',*header)+b''.join(blocks)
def endpoint(q):
 stem='refit'+str(q)
 path=Path(stem+'.bin')
 path.write_bytes(struct.pack('<5q',20000000*R,q,D,q,D)+body)
 dump=stem+'.lhs'
 with open(stem+'.log','w')as log:
  subprocess.run(['build/certify_k4_n7_exact',path,stem+'.json',dump],check=True,stdout=log)
  subprocess.run(['build/audit_all',path,'0' if q==L else '1','--fast-dump',dump,*proof['mass']],check=True,stdout=log)
 buf=Path(dump).read_bytes()
 den=int.from_bytes(buf[:16],'little')
 assert len(buf)==20+16*N and int.from_bytes(buf[16:20],'little')==N
 assert den==2520*S*R**2*D
 audit=Path(stem+'.log').read_text()
 assert '1295600/1295600' in audit
 print('endpoint',q,'base scan passed')
 for line in audit.splitlines():
  if 'CROSS-CHECK PASSED' in line or 'A2' in line:print(line.strip())
 return [int.from_bytes(buf[i:i+16],'little',signed=True)for i in range(20,len(buf),16)]
def triples(n):
 return [(a,b,c) for c in range(n) for a,b in choose(range(c),2)]
U=triples(7)
data=Path('data/k4_n7_tables.bin')
assert struct.unpack('iii',data.open('rb').read(12))==(964,N,63)
masks=np.memmap(data,'<u8','r',offset=12+8*964,shape=(N,))
assert masks.max()<1<<35
def selections():
 # Legal flag indices are ranks in increasing extension-mask order.
 P=list(choose(range(4),2));R=triples(4)
 def perm(m,p,ls):
  return sum(1<<i for i,e in enumerate(ls) if m>>ls.index(tuple(sorted(p[j] for j in e)))&1)
 table=np.zeros((16,64),np.uint32)
 flags=np.zeros((4,64),np.uint32)
 fs=proof['filters']
 assert 0<len(fs)<=20
 weight=[0]
 for j,(t,idx,w) in enumerate(fs):
  assert type(t) is int and 0<=t<=3 and type(w) is int and w>0
  assert all(type(i) is int and 0<=i<[64,56,50,45][t] for i in idx)
  flags[t,idx]|=1<<j
  weight+= [a+w for a in weight]
 assert 35*max(weight)<2**63
 for r in range(15):
  t=r.bit_count()
  std=(1<<t)-1
  legal=[m for m in range(64) if all(not(std>>i&1) or not all(m>>P.index(e)&1 for e in choose(b,2)) for i,b in enumerate(R))]
  assert len(legal)==[64,56,50,45][t]
  autos=[p for p in permutations(range(4)) if perm(r,p,R)==std]
  assert autos
  for m in range(64):
   ids=[perm(m,p,P) for p in autos]
   if ids[0] not in legal:continue
   codes={int(flags[t,legal.index(h)]) for h in ids}
   assert len(codes)==1
   table[r,m]=codes.pop()
 def bitset(es):
  ix=[U.index(tuple(sorted(e))) for e in es]
  assert ix==sorted(ix)
  return sum(1<<i for i in ix)
 rows=[]; remap=[]
 for A in choose(range(7),4):
  rest=sorted(set(range(7))-set(A))
  # With the catalog triple order, inserting a fixed vertex need not
  # preserve lexicographic pair order. Precompute the remapping below.
  for x in rest:
   ids=[U.index(tuple(sorted((a,b,x)))) for a,b in choose(A,2)]
   remap.append([sum(((m>>sorted(ids).index(i))&1)<<j for j,i in enumerate(ids)) for m in range(64)])
  rows.append([bitset(choose(A,3)),*[sum(1<<U.index(tuple(sorted((a,b,x)))) for a,b in choose(A,2)) for x in rest],bitset([rest])])
 packed=np.memmap(data,'<u4','r',offset=data.stat().st_size-N*140,shape=(N,35))
 result=np.empty((N,2),np.int64)
 scan=ct.CDLL('./scan.so').scan
 scan.argtypes=[ct.c_int]+[ct.c_void_p]*8
 scan.restype=None
 arrays=[masks,np.array(rows,np.uint64),table,packed,flags,np.array(weight,np.int64),result,np.array(remap,np.uint8)]
 scan(N,*[item.ctypes.data for item in arrays])
 print('filters',len(fs),'direct-mask and catalog counts agree on all rows')
 return result.tolist()
lo=endpoint(L);hi=endpoint(H)
counts=selections()
def branches():
 # The full independent scan receives indices generated here in Python.
 v=json.loads((cert/'branch.json').read_text())
 assert len(v)==16 and all(type(x) is int and x*x*5040<2**63 for x in v)
 coeffs=np.array(v,np.int64)
 col=np.empty((N,2),dtype=np.int64)
 positions=np.array([[U.index(tuple(sorted(t)))for t in
     [*choose(p[:4],3),*choose(p[:2]+p[4:6],3),(p[2],p[4],p[6])]]
        for p in permutations(range(7))],np.uint8)
 lib=ct.CDLL('./scan.so')
 for f,args in [(lib.branch,[masks,coeffs,col]),(lib.branch_all,[masks,coeffs,positions,col])]:
    f.argtypes=[ct.c_int]+[ct.c_void_p]*len(args)
    f.restype=None
    f(N,*[u.ctypes.data for u in args])
 print('two-root branch sums agree on every row, 2520 and 5040 scans')
 return col
terms=branches()
for i,(a,b) in enumerate(terms):
    lo[i]+=L*int(b)-D*int(a)
    hi[i]+=H*int(b)-D*int(a)
for q,nums in ((L,lo),(H,hi)):
 # A single filter contributes w*(q*selected - hits)/35S in density units.
 margin,i=min((q*2520*S*R**2-v-72*R**2*(q*b-D*a),i) for i,(v,(a,b)) in enumerate(zip(nums,counts,strict=True)))
 print('q',q,'minimum slack',margin,'/',2520*S*R**2*D,'row',i,'mask',int(masks[i]))
 assert margin>0
# The gap q - C_g(q) grows strictly on every row. Locate its largest root.
stream=open("slacks.tsv","w") if os.environ.get("LEAN_REPLAY")=="1" else None
p,r=0,1
for i,((a,b),u,v) in enumerate(zip(counts,lo,hi,strict=True)):
 l=L*2520*S*R**2-u-72*R**2*(L*b-D*a)
 h=H*2520*S*R**2-v-72*R**2*(H*b-D*a)
 assert h>l>0
 if stream:print(l,h,file=stream)
 num,den=L*h-H*l,D*(h-l)
 if p*den<r*num:p,r,witness=num,den,i
if stream:stream.close()
bound=Fraction(p,r)
print('exact upper bound',bound,'decimal',float(bound),'witness',witness)
assert Fraction(5,9)<bound<Fraction(L,D)
assert bound==Fraction(1383805262713437451,2483169915895340711) and witness==103
print('PASS',N,'at both endpoints, seconds',round(time.monotonic()-start,3))
