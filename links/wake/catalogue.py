"""Complete finite search using only ternary variables and triple constraints."""
from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

assert __debug__

def read():
    # Both reconstruction formulae were verified in ../valve.
    for row in (Path(__file__).parent.parent/'valve'/'attained.txt').read_text().splitlines():
        n, j, *masks = map(int, row.split())
        V = range(n)
        O = [{y for y in V if a >> y & 1} for a in masks]
        I = [{y for y in V if x in O[y]} for x in V]
        H = set()
        for t in combinations(V, 3):
            arcs = [(x,y,z) for x,y,z in permutations(t) if y in O[x]]
            if any(len(O[x].intersection(t)) == 2 for x in t):
                continue
            if len(arcs) == 1:
                x,y,z = arcs[0]
                if I[x] & O[y] & O[z]:
                    continue
            if arcs:
                H.add(t)
        yield n,j,H

def face(a,b,c):
    return max(a,b,c)>0 and (a,b)!=(1,1) and (a,c)!=(2,1) and (b,c)!=(2,2)

def table():
    # 0 blank, 1 forward, 2 reverse. A domain is a nonempty three-bit mask.
    for val in (False,True):
        patterns = [(1<<x,1<<y,1<<z) for x,y,z in product(range(3),repeat=3)
                    if face(x,y,z)==val]
        for a,b,c in product(range(1,8),repeat=3):
            p=q=r=0
            for x,y,z in patterns:
                if a&x and b&y and c&z:
                    p |= x
                    q |= y
                    r |= z
            yield (a,b,c,val),(p,q,r)

allowed = dict(table())

def search(n,H,k):
    V = range(n)
    pairs = list(combinations(V,2))
    index = {p:i for i,p in enumerate(pairs)}
    constraints = []
    watches = [[] for _ in pairs]
    for t in combinations(V,3):
        triple = tuple(index[p] for p in combinations(t,2))
        for e in triple:
            watches[e].append(len(constraints))
        constraints.append((*triple,t in H))
    rows = [[(index[min(x,y),max(x,y)], 2 if x<y else 4)
             for y in V if x != y] for x in V]
    def visit(dom,queue):
        while True:
            while queue:
                i,j,l,val = constraints[queue.pop()]
                masks = allowed[dom[i],dom[j],dom[l],val]
                if not masks[0]:
                    return
                for e,m in zip((i,j,l),masks):
                    if m != dom[e]:
                        dom[e] = m
                        queue.update(watches[e])
            if k:
                for row in rows:
                    possible = [(e,b) for e,b in row if dom[e]&b]
                    if len(possible)<k:
                        return
                    if len(possible)==k:
                        for e,b in possible:
                            if dom[e]!=b:
                                dom[e]=b
                                queue.update(watches[e])
            if not queue:
                break
        undecided = [i for i,d in enumerate(dom) if d.bit_count()>1]
        if not undecided:
            return dom
        i=min(undecided,key=lambda i:dom[i].bit_count())
        for b in (2,4,1):
            if dom[i]&b:
                nxt=dom.copy()
                nxt[i]=b
                ans=visit(nxt,set(watches[i]))
                if ans:
                    return ans
    ans=visit([7]*len(pairs),set(range(len(constraints))))
    if ans:
        out=[0]*n
        for (x,y),d in zip(pairs,ans):
            if d==2:out[x]|=1<<y
            if d==4:out[y]|=1<<x
        assert min(m.bit_count() for m in out)>=k
        for t in combinations(V,3):
            real = any(out[x]>>y & 1 for x,y,z in permutations(t)) and not any(
                out[x]>>y & out[x]>>z & 1 for x,y,z in permutations(t))
            assert real == (t in H)
        return out

if __name__=='__main__':
    stats=defaultdict(lambda:[0,0,0])
    for n,j,H in read():
        a=search(n,H,n//3)
        b=a or search(n,H,0)
        stats[n][0]+=1
        stats[n][1]+=int(bool(b))
        stats[n][2]+=int(bool(a))
        print(n,j,2 if a else 1 if b else 0,*(b or []),flush=True)
    for n,c in stats.items():
        print('summary',n,*c)
    assert [sum(c[i]for c in stats.values())for i in range(3)]==[218,203,184]
