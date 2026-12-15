import json
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
import audit as a
from residue import prep

def corrections():
 groups=defaultdict(list)
 with open('kernels.log')as f:
    next(f)
    for _ in range(10):
        h,n,i,j,k,w=map(int,next(f).split())
        groups[h].append([i,j,k])
 assert len(groups)==8
 data=json.load(open('cert.json'))
 Z={h:(mp,R)for h,mp,R in data['8']}
 dot=defaultdict(lambda:F(0))
 for h,rows in groups.items():
    keys=sorted(set(i for b in rows for i in b))
    # Orthogonal basis of the span of the constraints, without normalization
    norms=[]
    for b in rows:
        f=[F(b.count(i))for i in keys]
        for u in norms:
            c=sum(v*z for v,z in zip(f,u))/sum(v*v for v in u)
            f=[v-c*z for v,z in zip(f,u)]
        assert any(f)
        norms.append(f)
    mp,R=Z[h]
    r=[tuple(row[mp[str(i)]]for row in R)if str(i)in mp else (0,)*len(R)for i in keys]
    diff={}
    for i,v in enumerate(keys):
        diff[v]=[F(0)]*len(R)
        for u in norms:
            c=u[i]/sum(x*x for x in u)
            for j,z in enumerate(zip(*r)):
                diff[v][j]-=c*sum(x*y for x,y in zip(u,z))
    for b in rows:
        for t in range(len(R)):
            assert sum(r[keys.index(i)][t]+diff[i][t]for i in b)==0
    for i in keys:
        for j in set(map(int,mp))|set(keys):
            if j in keys and j<i:continue
            w=[row[mp[str(j)]]for row in R]if str(j)in mp else [0]*len(R)
            d=diff.get(j,[0]*len(R))
            dot[h,i,j]=dot[h,j,i]=sum(x*b+y*a+x*y for x,y,a,b in zip(diff[i],d,r[keys.index(i)],w))
 print('projected blocks',len(groups),'inner products changed',sum(v!=0 for v in dot.values()))
 return dot
def compare(L,score,ratios):
 D=corrections()

 E=[(i,j,k) for k in range(8)for i,j in combinations(range(k),2)]
 q=[(i,j,[k for k,t in enumerate(E)if i not in t and j not in t])for i,j in combinations(range(8),2)]
 add=[]
 for row in open('tight.txt'):
    g,*z=map(int,row.split())
    delta=sum(2*D[a.seen[a.proj(g,w)],z[i],z[j]]for i,j,w in q)
    add.append(delta)
 from template import counts
 c=counts()
 gain=sum(v*add[r]for r,v in c.items())/(3**8*10**22)
 print('average change',gain,float(gain))
 print('row shifts',min(map(float,add))/1e22,max(map(float,add))/1e22)
 shifts=[F(471*10**35,1000*10**22)*d/(sum(L[int(i)][1]for i in line.split()[1:])+F(471*10**35,1000*56*10**22)*b) for d,line,(_,b) in zip(add,open('tight.txt'),score,strict=True)]
 old=ratios
 new=[x+y for x,y in zip(old,shifts,strict=True)]
 print('changed',sum(x!=y for x,y in zip(old,new)),'new worst',new.index(max(new)),max(new),float(max(new)))
 print('previous worst',old.index(max(old)),float(new[old.index(max(old))]))
 assert gain==-F(3334084451261254178719,2733750000000000000000000)
