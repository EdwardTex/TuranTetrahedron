"""Check the cycle masks, signed rows and a smallest single-pair trap."""
from itertools import combinations, product


def cyclic():
    cases = []
    for u,a,b,v in product(range(4),repeat=4):
        def bit(i,j,r):
            return (((u,a),(b,v))[i][j] >> r)&1

        def change(i,j):
            return bit(i,j,1)-bit(i,j,0)
        if change(0,0)!=change(1,1) or change(0,1)+change(1,0)!=2*change(0,0):
            continue
        if any(r==t!=s and bit(i,j,r) and bit(i,k,s) and bit(j,k,t)
               for i,j,k,r,s,t in product((0,1),repeat=6)):
            continue
        assert u==v==0 or u==v==a==b in (1,2)
        cases.append((u,a,b,v))
    print('cyclic restrictions',cases)


def signed_rows():
    tests=0
    for rest in product(range(3),repeat=5):
        colors=(0,)+rest
        for signs in product((1,2),repeat=4):
            direction=(1,)+signs

            def out(a,b):
                return (colors[b]-colors[a])%3==direction[min(a,b)]

            def face(a,b,d):
                return not (colors[a]==colors[b]==colors[d] or
                            out(a,b) and out(a,d) or out(b,a) and out(b,d) or
                            out(d,b) and out(d,a))
            for root in range(6):
                leaves=[i for i in range(6) if i!=root]
                assert not all(sum(face(root,a,b) for b in leaves if a!=b)==2 for a in leaves)
                tests+=1
    print('signed rows:',tests,'rooted orders, no induced pentagon')


def valid(n,H):
    return not any(all(t in H for t in combinations(q,3)) for q in combinations(range(n),4))


def stable(n,H):
    for a,b in combinations(range(n),2):
        others=sorted(set(range(n))-{a,b})
        count=sum(tuple(sorted((a,b,v))) in H for v in others)
        for choice in combinations(others,count+1):
            if not any(tuple(sorted((a,x,y))) in H and tuple(sorted((b,x,y))) in H
                       for x,y in combinations(choice,2)):
                return False
    return True


def search(n):
    # Relabel the root and its five leaves. The link on them is prescribed.
    cycle={(0,1,5)} | {(0,i,i+1) for i in range(1,5)}
    free=[e for e in combinations(range(n),3) if e[0]>0 or e[2]>5]
    # At most 7 faces on five leaves or 23 on seven vertices, by the catalogue.
    for total in range({6:12,7:23}[n],4,-1):
        for extra in combinations(free,total-5):
            H=cycle.union(extra)
            if valid(n,H) and stable(n,H):
                return H


def escape():
    assert search(6) is None
    H=search(7)
    assert len(H)==22
    remove=(0,2,6)
    add=[(0,2,4),(2,3,6)]
    target=H.difference([remove]).union(add)
    assert len(target)==23 and valid(7,target)
    for face in add:
        blockers=[q for q in combinations(range(7),4) if set(face)<=set(q) and
                  all(t in H or t==face for t in combinations(q,3))]
        assert len(blockers)==1 and set(remove)<=set(blockers[0])
    assert len(set(add[0]) & set(add[1]))==1
    print('7-vertex trap:', ' '.join(''.join(map(str,t)) for t in sorted(H)))
    print('shared cost: -026 +024 +236')


if __name__=='__main__':
    cyclic()
    signed_rows()
    escape()
