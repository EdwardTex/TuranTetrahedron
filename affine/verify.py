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
z=proof['z']
assert len(z)==63 and all(type(a) is int and abs(a)<S for a in z)
# Add positive and negative shifts separately. At q_lo=q_hi the net sign is exact.
old=struct.unpack_from('<126q',orig,104)
def endpoint(q,delta=z):
 assert len(delta)==63 and all(type(a) is int and abs(a)<S for a in delta)
 new=[v+max(0,delta[i%63]*(1 if i<63 else -1)) for i,v in enumerate(old)]
 stem='affine'+str(q)
 path=Path(stem+'.bin')
 path.write_bytes(orig[:8]+struct.pack('<4q',q,D,q,D)+orig[40:104]+struct.pack('<126q',*new)+orig[1112:])
 dump=stem+'.lhs'
 with open(stem+'.log','w') as log:
  subprocess.run(['build/certify_k4_n7_exact',path,stem+'.json',dump],check=True,stdout=log)
  subprocess.run(['build/audit_all',path,'0' if q==L else '1','--fast-dump',dump,*proof['mass']],check=True,stdout=log)
 buf=Path(dump).read_bytes()
 den=int.from_bytes(buf[:16],'little')
 assert len(buf)==20+16*N and int.from_bytes(buf[16:20],'little')==N
 assert den==2520*S*D
 audit=Path(stem+'.log').read_text()
 assert '1295600/1295600' in audit
 print('endpoint',q,'base scan and full permutation audit passed')
 for line in audit.splitlines():
  if 'CROSS-CHECK PASSED' in line or 'A2' in line: print(line.strip())
 return [int.from_bytes(buf[i:i+16],'little',signed=True) for i in range(20,len(buf),16)]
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
def barrier(lo,hi):
 # Decode all pointed five-subsets independently, including every relabeling
 # with fixed root. Previously unseen columns have zero multiplicity.
 mass={int(i):w for i,w in proof['mass'].items()}
 assert len(mass)==28 and all(0<=i<N and type(w) is int and w>0 for i,w in mass.items())
 residual={};excess=0
 for i,w in mass.items():
  g=int(masks[i])
  def edge(e):return (g>>U.index(tuple(sorted(e))))&1
  for A in choose(range(7),5):
   for a in A:
    typ=min(sum(edge(e)<<j for j,e in enumerate(choose((a,)+p,3))) for p in permutations(set(A)-{a}))
    residual[typ]=residual.get(typ,0)+w*(D*edge([a,*set(range(7)).difference(A)])-T)
  excess+=w*((H-T)*lo[i]+(T-L)*hi[i]-(H-L)*2520*S*T)
 assert all(a==0 for a in residual.values()) and excess>0
 print('barrier rows',len(mass),'nonzero-support types',len(residual),'mean surplus at threshold',float(Fraction(excess,(H-L)*2520*S*D*sum(mass.values()))))
lo=endpoint(L);hi=endpoint(H)
barrier(lo,hi)
counts=selections()
for q,nums in ((L,lo),(H,hi)):
 # A single filter contributes w*(q*selected - hits)/35S in density units.
 margin,i=min((q*2520*S-v-72*(q*b-D*a),i) for i,(v,(a,b)) in enumerate(zip(nums,counts,strict=True)))
 print('q',q,'minimum slack',margin,'/',2520*S*D,'row',i,'mask',int(masks[i]))
 assert margin>0
# The gap q - C_g(q) grows strictly on every row. Locate its largest root.
p,r=0,1
for i,((a,b),u,v) in enumerate(zip(counts,lo,hi,strict=True)):
 l=L*2520*S-u-72*(L*b-D*a)
 h=H*2520*S-v-72*(H*b-D*a)
 assert h>l>0
 num,den=L*h-H*l,D*(h-l)
 if p*den<r*num:p,r,witness=num,den,i
bound=Fraction(p,r)
print('exact upper bound',bound,'decimal',float(bound),'witness',witness)
assert Fraction(5,9)<bound<Fraction(L,D)
# A second pair of exhaustive scans, with independently re-optimized
# pointed weights and no selections, brackets the fixed-background optimum.
control=json.loads((here/'control.json').read_bytes())
R=557463716
for q in (R,H):
 m=max(endpoint(q,control))
 assert m<q*2520*S
 print('control q',q,'minimum slack',q*2520*S-m,'/',2520*S*D)
print('PASS',N,'models at both endpoints, seconds',round(time.monotonic()-start,3))
