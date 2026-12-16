"""Check both the T6 dichotomy and the sixty candidate sets."""
from collections import Counter
from itertools import combinations, product, permutations

V = range(6)
def edge(x,y,z):
    a,b,c = sorted([x//2,y//2,z//2])
    return a<b<c or a==b and (b+1)%3==c or b==c and (b+1)%3==a
def labels():
    faces = {t for t in combinations(V,3) if edge(*t)}
    tables=set()
    for p in permutations(V):
        tables.add(tuple(sorted(tuple(sorted(p[i] for i in t)) for t in faces)))
    assert len(faces)==14 and len(tables)==30
    canonical=[(i,j,k) for k in V for i,j in combinations(range(k),2)]
    assert tuple(sorted(t for i,t in enumerate(canonical) if 261091>>i&1)) in tables
    print("T6: 30 labellings of the 14-face type")
def allowed(x):
    R=[y for y in V if x!=y]
    return [set(Y) for l in range(6) for Y in combinations(R,l)
            if not any(edge(x,y,z) for y,z in combinations(Y,2))]
def check():
    adj=[allowed(x) for x in V]
    # Link triangles are exactly one vertex from the next group and both from the previous one.
    for x in V:
        for Y in combinations([y for y in V if x!=y],3):
            assert all(edge(x,u,v) for u,v in combinations(Y,2)) == (
                sorted((y//2-x//2)%3 for y in Y)==[1,2,2])
    def enum(D):
        x=len(D)
        if x==6:
            yield D
            return
        for Y in adj[x]:
            if all(x not in D[y] for y in Y if y<x):
                yield from enum(D+[Y])
    stat=Counter()
    for D in enum([]):
        arcs={(x,y) for x in V for y in D[x]}
        fw={(x,y) for x,y in arcs if (y//2-x//2)%3==1}
        if any((x,2*((x//2+1)%3)+u) in fw
               and all((2*((x//2+2)%3)+v,x) not in arcs for v in range(2))
               for x in V for u in range(2)):
            stat['no predecessor']+=1
        elif not fw:
            stat['no forward']+=1
        elif any((x,y) in fw and (y,z) in fw and (z,x) in fw
                 for x,y,z in product([0,1],[2,3],[4,5])):
            stat['triangle']+=1
        else:
            assert arcs==fw and all(len(Y)==1 for Y in D)
            order=[0]
            for _ in range(5):
                order.append(next(iter(D[order[-1]])))
            assert len(set(order))==6 and 0 in D[order[-1]]
            stat['hexagon']+=1
    print('T6, only forward predecessors required:',stat)
    assert stat['hexagon']==4

# 0 blank, 1 old to new, 2 new to old.
def costs(t):
    a=0
    for seq in (t,tuple((-i)%3 for i in t[::-1])):
        for k in V:
            r=seq[k:]+seq[:k]
            if r[0]==1:a+=2
            for j in range(1,4):
                if r[j]==1 and not any(r[:j]):a+=3
            if r[0]==2 and not any(r[1:4]) and r[4]==1:a+=3
    assert a-2*sum(x!=0 for x in t)<=24
    return a
if __name__=='__main__':
    labels()
    check()
    c=Counter(costs(t) for t in product(range(3),repeat=6))
    assert max(c)==30
    print('729 words, weighted loads:',dict(sorted(c.items())))
