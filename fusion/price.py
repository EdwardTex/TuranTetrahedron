from itertools import combinations_with_replacement
from fractions import Fraction as F
import subprocess
def price(path,a,R,H,sta,t,Z6,Z7,rooted,dot,maxsq,b,charge):
 def ceil(n,d):return -((-1000000000*n)//d)
 unit=t*t
 with open(path/'price.txt','w')as out:
    for h in Z6:
        C=Z6[h]+(28*t//1000000)*442541*sum(sta.get(k,0)for k in rooted(h))
        print(h,ceil(C,unit),*[28000000000*sta.get(k,0)//t for k in rooted(h)],file=out)
    print(ceil(336*maxsq(7),unit),file=out)
    for i,m in enumerate(R):
        s=Z7[i]-sum(Z6[a.seen[a.proj(m,p)]]for p in a.J)
        assert s==0;print(-8*charge[i],file=out)
    for h,mp in H[8].items():
        for i,j in combinations_with_replacement(sorted(mp),2):
            print(h,i,j,ceil(dot(8,h,i,j),unit),file=out)
 import os
 sol=subprocess.check_output([os.environ.get('PRICEBIN','/tmp/price8'),str(path/'price.txt')],text=True)
 print(sol,flush=True)
 ds=[]
 for line in sol.strip().splitlines()[-8:]:
    i,n,c=map(int,line.split());assert i==len(ds)
    ds.append(F(c,56*10**9))
 return max(x/(8-i) for i,x in enumerate(ds))
