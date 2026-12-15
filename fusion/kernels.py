from itertools import permutations, combinations, product
from collections import Counter
def roots():
 def edges(n):return [(i,j,k)for k in range(n)for i,j in combinations(range(k),2)]
 def mask(a):
    def edge(t):
        u,v,w=sorted(a[i] for i in t)
        if u<v<w:return True
        return (u==v and (u+1)%3==w)or(v==w and (v+1)%3==u)
    return sum(int(edge(t))<<i for i,t in enumerate(edges(len(a))))
 def orbit(g,n):
    E=edges(n)
    pos={p:k for k,t in enumerate(E)for p in permutations(t)}
    ones=[t for k,t in enumerate(E)if g>>k&1]
    for p in permutations(range(n)):
        yield sum(1<<pos[p[i],p[j],p[k]]for i,j,k in ones)
 def triples(n):
    for a in range(n+1):
        for b in range(n+1-a):
            c=n-a-b
            s=(a,b,c)
            if s>=max((b,c,a),(c,a,b)):yield [0]*a+[1]*b+[2]*c
 B={int(z.split()[1]):i for i,z in enumerate(open('joint.tsv'))}
 idx={}
 for a in triples(7):
    H=set(orbit(mask(a),7));i,=H&B.keys()
    idx.update(dict.fromkeys(H,B[i]))
 import json
 data=json.load(open('cert.json'))
 Z={h:(mp,R)for h,mp,R in data['8']}
 q=Counter()
 for a in product(range(3),repeat=6):
    b=tuple(sorted(idx[mask(a+(u,))]for u in range(3)))
    g=mask(a)
    q[g,b]+=1
 hits=Counter()
 for (g,b),n in q.items():
    hits[min(orbit(g,6)),b]+=n
 total=0
 print("mask multiplicity classes sumNormSquared")
 for (h,b),n in sorted(hits.items()):
    mp,R=Z.get(h,({},[]))
    d=sum(sum(u[mp[str(i)]]for i in b if str(i)in mp)**2 for u in R)
    print(h,n,*b,d);total+=n*d
 from fractions import Fraction as F
 t=F(56*total,3**8*10**22)
 print("contribution of 8-blocks at equality",t,float(t))
 assert sum(hits.values())==729
if __name__=='__main__':roots()
