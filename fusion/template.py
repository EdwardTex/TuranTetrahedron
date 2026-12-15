from itertools import permutations, combinations, product
from collections import Counter
def counts():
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
 X=[list(map(int,l.split()))for l in open('tight.txt')]
 book={tuple(sorted(x)):i for i,(g,*x)in enumerate(X)}
 assert len(book)==len(X)
 def row(a):return book[tuple(sorted(idx[mask(a[:i]+a[i+1:])]for i in range(8)))]
 for a in triples(8):
    assert X[row(a)][0] in orbit(mask(a),8)
 c=Counter(row(a)for a in product(range(3),repeat=8))
 assert sum(c.values())==3**8
 assert 9*sum(k*X[i][0].bit_count()for i,k in c.items())==5*56*3**8
 return c
if __name__=='__main__':print(counts())
