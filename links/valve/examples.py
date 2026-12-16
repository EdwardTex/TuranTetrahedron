"""Independent replay on unordered triples and all four-sets."""
from itertools import combinations, permutations
from collections import Counter

assert __debug__
for n,steps,size,single in [
    (15,{1,2,6,7,12},255,[(5,11),(10,11)]),
    (21,{1,2,6,12,14,16,18},679,[(4,10),(8,10),(10,11)])]:
    V=range(n)
    O=[{(x+s)%n for s in steps}for x in V]
    I=[{(x-s)%n for s in steps}for x in V]
    assert all(not O[x]&I[x] and len(O[x])==len(I[x])==n//3 for x in V)
    H=set()
    kinds=Counter()
    for t in combinations(V,3):
        arcs=[(x,y,z)for x,y,z in permutations(t)if y in O[x]]
        if not arcs or len({x for x,y,z in arcs})!=len(arcs):
            continue
        if len(arcs)==1:
            (x,y,z),=arcs
            if O[y]&O[z]&I[x]:
                continue
            kinds[(x-z)%n,(y-z)%n]+=1
        H.add(t)
    assert len(H)==size and kinds==Counter({s:n for s in single})
    assert all(any(t not in H for t in combinations(q,3))for q in combinations(V,4))
    print(n,len(H),dict(kinds))
    R=[s for s in combinations(range(1,n),n//3)
       if not any((0,i,j) in H for i,j in combinations(s,2))]
    assert R==[tuple(sorted(steps))]
    print(n,'unique largest independent set at root zero',R)
    def face(x,y,z):
        return tuple(sorted((x,y,z))) in H
    def table(x,y,z):
        return face(x,y,z) or (x==y and z in O[x]) or (x==z and y in O[x]) or (y==z and x in O[y])
    def code(i,j):
        return sum(face(i,j,z) for z in V)
    for i in range(1,n):
        assert code(0,i)>n//3
        U=set(V)-{0,i}
        def more(k,T):
            if not k:
                return True
            while len(T)>=k:
                v=T.pop()
                if more(k-1,{w for w in T if not(face(0,v,w) and face(i,v,w))}):
                    return True
            return False
        assert not more(code(0,i)+1,U)
    p,q=([0,2],[6,8]) if n==15 else ([0,1],[4,5])
    v=[int(x in p)-int(x in q) for x in V]
    assert sum(v[i]*v[j]*code(i,j) for i in V for j in V)+4*(n//3)==2
    for a,b in [(p,q),(q,p)]:
        f=dict(zip(b,a))
        J={t for t in combinations(V,3) if table(*(f.get(i,i)for i in t))}
        assert all(any(t not in J for t in combinations(s,3)) for s in combinations(V,4))
        gain=int(a==p or n==21)
        assert len(J)==len(H)+gain
        print('duplicated',a,'removed',b,'net',gain)
    # When the root's own type is in an independent support, an outgoing
    # type conflicts with it and incoming types have loops.
    blank=set(V)-{0}-O[0]-I[0]
    assert max(len(U) for s in range(len(blank)+1) for U in combinations(blank,s)
               if all((0,i,j)not in H for i,j in combinations(U,2))) == n//3-2
