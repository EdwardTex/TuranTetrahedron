from itertools import combinations, permutations, product
def gen(n):
 V=range(n)
 if n==11:offs=[1,3,5];ts=[(0,1,2),(0,1,7),(0,1,8),(0,1,9),(0,2,5),(0,2,6),(0,2,7),(0,3,6),(0,3,7)]
 if n==3:offs=[1];ts=[(0,1,2)]
 S={tuple(sorted((i,(i+j)%n,(i+k)%n))) for i in V for _,j,k in ts+[(0,0,x) for x in offs]}
 return lambda x,y,z:tuple(sorted((x,y,z)))in S
if not __debug__:raise RuntimeError("Do not use -O")
def certify():
    V=range(11);H=gen(11)
    def mask(i,j):
        return sum(1<<k for k in V if H(i,j,k))
    assert [mask(0,i)for i in V]==[42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
    for i,j,k in product(V,repeat=3):
        assert H(i,j,k)==(mask(i,j)&mask(j,k)&mask(i,k)==0)
    for j in V:
        def edge(x,y):return H(0,x,y) and H(j,x,y)
        old=[x for x in V if H(0,j,x)]
        assert not any(edge(x,y)for x,y in product(old,repeat=2))
        margin=100
        for w in range(1<<11):
            s=[x for x in V if w>>x&1]
            if s==old or any(edge(x,y)for x,y in combinations(s,2)):continue
            bulk=[x for x in s if not edge(x,x)]
            assert len(bulk)<=len(old)
            current=3*len(old)-(0 in old)-(j in old)
            upper=3*len(bulk)+len(s)-len(bulk)-(0 in bulk)-(j in bulk)
            assert upper<current
            margin=min(margin,current-upper)
        print("pair",0,j,"strict margin at 3",margin)

def run(n,groups):
    m=n//groups
    assert n%groups==0 and m>=7
    V=range(n);U=range(2,n);H=gen(groups)
    # Same 0,1 starting pair and third vertex 2 in both experiments.
    c=[i//m for i in V]
    c[2],c[m]=c[m],c[2]
    def target(i,j,k):return H(c[i],c[j],c[k])
    L=[[0]*n for _ in V]
    count=0
    def toggle(a,b,d,add):
        nonlocal count
        assert len({a,b,d})==3
        if add:assert not(L[a][b]&L[b][d]&L[a][d])
        for x,y,z in permutations((a,b,d)):
            assert bool(L[x][y]>>z&1)!=add
            L[x][y]^=1<<z
        count+=1 if add else -1
    toggle(0,1,2,True)
    for x,y in combinations(U,2):
        for a in (0,1):toggle(a,x,y,True)
    start=count;assert start==(n-2)*(n-3)+1
    gains=[]
    for x,y in combinations(U,2):
        if target(0,x,y):continue
        old=count
        for a in (0,1):toggle(a,x,y,False)
        for z in U:
            if z!=x and z!=y and not L[x][y]>>z&1 and target(x,y,z):
                toggle(x,y,z,True)
        assert count-old>=m-6>0
        gains.append(count-old)
    old=count
    for z in U:
        if z!=2 and target(0,1,z):toggle(0,1,z,True)
    gains.append(count-old)
    for x,y,z in combinations(V,3):
        assert target(x,y,z)==bool(L[x][y]>>z&1)
    assert min(gains)>0
    print(n,groups,"start",start,"steps",len(gains),"min gain",min(gains),"final",count)
    if groups==11:assert 2*count==231*m**3-33*m*m
    if groups==3:assert 2*count==5*m**3-3*m*m
    return count
certify()
for n in (99,132,165):
    assert run(n,11)<run(n,3)

def key(a,b,c):return tuple(sorted((a,b,c)))
def initial(n):
 return {key(x,i,j)for x in [0,1] for i,j in combinations(range(2,n),2)}|{(0,1,2)}
def scan(n,H,e):
    a,b=e
    Y=[i for i in range(n) if i not in e]
    S={i for i in Y if key(a,b,i)in H}
    C={(i,j)for i,j in combinations(Y,2) if key(a,i,j)in H and key(b,i,j)in H}
    for m in range(n-2,len(S),-1):
        z=[s for s in combinations(Y,m)if not any(x in s and y in s for x,y in C)]
        if z:return len(z[0])-len(S),z
    return 0,[]
def flip(H,e,t):return {h for h in H if not set(e)<=set(h)}|{key(*e,i) for i in t}
steps=[((2,6),(3,4,5,7,8)),((2,8),(3,4,5,6,7)),((5,7),(3,4,6,8)),((3,4),(6,7,8)),((0,1),(2,6))]
H=initial(9)
V=range(9)
for idx,st in enumerate(steps+[None]):
    assert all(not all(t in H for t in combinations(q,3))for q in combinations(V,4))
    b=max(scan(9,H,e)[0]for e in combinations(V,2))
    if st:
        g,z=scan(9,H,st[0])
        assert g==b and st[1]in z
        new=flip(H,*st)
        print(idx,len(H),b,st,'drop',sorted(H-new),'add',sorted(new-H))
        H=new
    else:
        print(idx,len(H),b)
        assert b==0 and len(H)==52
T={(x,y,z) for x,y,z in combinations(V,3)if len({x//3,y//3,z//3})==3 or any(
    i//3==j//3 and k//3==(i//3+1)%3 for i,j,k in [(x,y,z),(x,z,y),(y,z,x)])}
assert len(T)==54 and all(not all(t in T for t in combinations(q,3)) for q in combinations(V,4))
print('balanced',len(T))
