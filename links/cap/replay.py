"""Five letters. Integer Fourier-Motzkin, including strict inequalities."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from functools import lru_cache

V=tuple(range(5))
E=list(combinations(V,2))
Q=list(combinations(V,4))
P=list(permutations(V))

def graphs():
    seen=set()
    for bits in product((0,1,2),repeat=10):
        D=frozenset((i,j) if t==1 else (j,i) for (i,j),t in zip(E,bits) if t)
        if D in seen or len({i for i,j in D})<5:continue
        seen.update(frozenset((p[i],p[j]) for i,j in D) for p in P)
        yield D

def row(pos,neg=(),strict=False):
    return (tuple(pos.count(i)-neg.count(i) for i in V),strict)

@lru_cache(None)
def feasible(rows):
    if not rows:return True
    if any(max(v,default=0)<=0 and (s or min(v,default=0)<0) for v,s in rows):
        return False  # remaining coordinates strictly positive
    rows=[(v,s) for v,s in rows if min(v,default=0)<0]
    if not rows:return True
    j=min(range(len(rows[0][0])),key=lambda k:sum(v[k]>0 for v,s in rows)*sum(v[k]<0 for v,s in rows))
    # Positivity of the eliminated coordinate must also enter the projection.
    unit=tuple(int(i==j) for i in range(len(rows[0][0])))
    rows.append((unit,True))
    parts={t:[] for t in (-1,0,1)}
    for v,s in rows:
        a=v[j]
        parts[(a>0)-(a<0)].append((abs(a),v[:j]+v[j+1:],s))
    new={(v,s) for a,v,s in parts[0]}
    for a,v,s in parts[1]:
        for b,w,t in parts[-1]:
            h=tuple(b*x+a*y for x,y in zip(v,w))
            d=gcd(*h) or 1
            new.add((tuple(x//d for x in h),s or t))
    return feasible(frozenset(new))

def search():
    count=Counter()
    for D in graphs():
        count['D']+=1
        O=[tuple(k for k in V if (i,k) in D) for i in V]
        B=[(i,j) for i,j in E if j not in O[i] and i not in O[j]]
        if sum(max(len(O[i]),len(O[j])) for i,j in B)<5:continue
        op=[q for q in Q if all(len(set(q)&set(O[i]))<=1 for i in q)]
        def choices(i,j):
            yield None
            for a,b in [(i,j),(j,i)]:
                if not any(a in q and b in q and set(q)&set(O[a]) for q in op):continue
                for n in range(1,len(O[a])+1):
                    for u in range(int(n==1),2):yield ((a,b),(n,u))
        for L in product(*(choices(i,j) for i,j in B)):
            J=dict(e for e in L if e)
            if sum(n+u-1 for n,u in J.values())<5:continue
            count['large']+=1
            A=[]
            for i in V:
                U=tuple(j for (a,j),(n,u) in J.items() if i==a and u)
                A.extend([row(O[i],(i,)),row(V,(O[i]+U)*2)])
            for i,j in B:
                if (i,j) not in J and (j,i) not in J:
                    A.extend([row(O[k],(i,j)) for k in (i,j)])
            for (i,j),(n,u) in J.items():
                A.append(row(O[i],(j,)*n,n==1))
                if n==len(O[i]):
                    A.extend(row((k,),(j,)) for k in O[i])
            if not feasible(frozenset(A)):continue
            count['weights']+=1
            def mixed(i,j,k):
                return (k,j) in J and not J[k,j][1]
            tight=[(i,j) for (i,j),(n,u) in J.items() if u and n==len(O[i])]
            blocked={frozenset((i,j,k)) for i,j in tight for k in O[i]}
            need=[(i,j) for i,j in tight if not any(mixed(i,j,k) for k in O[i])]
            def extra(i,j):
                for k in V:
                    h=frozenset((i,j,k))
                    if len(h)<3 or h in blocked:continue
                    if any(len(h & set(O[x]))>1 for x in h):continue
                    yield h
            slots=[set(extra(i,j)) for i,j in need]
            if any(len(set().union(*S))<r for r in range(1,len(slots)+1)
                   for S in combinations(slots,r)):continue
            count['matching']+=1
            def viable(i,j):
                if len(O[i])!=2:return True
                k,=set(V)-{i,j}-set(O[i])
                if mixed(i,j,k):return True
                return any(feasible(frozenset(A+[row((a,),(k,),True)])) for a in O[i])
            if not all(viable(i,j) for i,j in need):continue
            count['remaining']+=1
            assert D-{(3,1),(3,2)}=={(0,3),(0,4),(1,2),(2,4),(3,4),(4,1)}
            l,=set(O[3])-{4}
            j,={1,2}-{l}
            assert J=={(0,j):(2,0),(0,l):(2,1),(3,j):(2,1)}
            assert (0,l) in need and (3,j) in need
            print('D',sorted(D),'states',sorted(J.items()))
    assert count==dict(D=152,large=573,weights=47,matching=5,remaining=2)
    print(count)

def obstruction():
    # Expand letter 1 into neutral and universal types, encoded 1 and 4.
    def face(t,after):
        a,b,c=sorted(1 if i==4 else i for i in t)
        if a==c:return False
        if a<b<c:return after or (a,b,c)!=(1,2,3)
        i,j=(a,c) if a==b else (c,a)
        if (i,j)==(1,3):return not after and 4 in t
        return (i,j) in {(0,1),(1,2),(2,0),(3,0)}
    for after in (False,True):
        bad=[q for q in product(V,repeat=4) if all(face(t,after) for t in combinations(q,3))]
        assert len(bad)==(48 if after else 0)
        print('after' if after else 'before',len(bad),'ordered tetrahedra')

if __name__=='__main__':
    obstruction()
    search()
