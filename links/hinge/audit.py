"""Independent finite checks. No floating point or solver dependencies."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product

# W on two copies of the receiving XOR letter.  A common internal
# orientation has been fixed.  Distinct states have positive distance.
def target(n):
    pairs = list(combinations(range(n),2))
    for rows in product(((1,0),(0,1),(1,1)),repeat=len(pairs)):
        w = [[0]*n for _ in range(n)]
        for (i,j),(p,q) in zip(pairs, rows):
            w[i][j],w[j][i] = p,q
        if any(w[i][j] and w[j][k] and w[i][k] for i,j,k in permutations(range(n),3)):
            continue
        yield w

three = list(target(3))
assert len(three)==2
assert all(sum(map(sum,w))%2 == 1 for w in three)
assert len(list(target(4)))==0
print("Three states: two cycles, both have odd sum of squared distances.")
# A two-state asymmetric table makes the row/column derivative
# identity impossible at every p, since the discrepancy is constant.
for w in target(2):
    dif = [w[1][j]-w[0][j]-w[j][1]+w[j][0] for j in range(2)]
    assert dif[0] == dif[1]
    assert (dif[0]==0) == (w[0][1]==w[1][0])

# With a partial 02, k*y - y + l = 0.
even = (-2,0,2)
ys = {Q(l,1-k) for k,l in product(even,repeat=2)}
assert {y for y in ys if 1 <= y <= 2} == {2}

# With only 01 partial, the 'before' equation has given
# b=1, t=2a-1, g=a.  This verifies the remaining 'after' cases,
# retaining the case which would slip through without K_1.
cases=[]
for u,v,k in product((-3,-1,1),(-1,1),even):
    assert 3*u+v != 0
    a=Q(u-1-k,3*u+v)
    y=3*a-1
    if 2 <= 3*a <= 3:
        cases.append((a,y,u,v,k))
assert {c[:2] for c in cases} == {(Q(3,4),Q(5,4)),(1,2)}
assert {c[:2] for c in cases if c[2]!=-3 or c[1]<=c[0]} == {(1,2)}
print("After stationarity:",cases)
print("The pair (3/4,5/4) is excluded by the second variation at letter 1.")

# Check the arithmetic of the earliest-root slot.  The stronger
# congruence is not needed for the proof.
w = [1,2,1,1]
base = {'000':0,'001':0,'002':0,'003':-1,'010':0,'011':0,
        '020':0,'022':0,'030':-1,'033':1}
values = {k:[v] for k,v in base.items()}
for k in ('012','021'): values[k]=[-2,0]
for k in ('013','031','023','032'): values[k]=[-1,1]
assert set(values)=={f'0{i}{j}' for i,j in product(range(4),repeat=2)}
nums = {sum(w[int(k[1])]*w[int(k[2])]*v for k,v in zip(values,row))
        for row in product(*values.values())}
U = Q(219783668420166481,394408885067163152)
assert 2 < Q(25,9) < 25*(2*U-1) < 3
assert not any(Q(25,9) <= v <= 25*(2*U-1) for v in nums)
print("Terminal obstruction, earliest-0 numerators:",sorted(nums))

# A legal three-state example without the optimality hypothesis.
# J=1 is the receiving letter and I=0 the source. Only J before I
# uses three labels. All other mixed words are zero.
def lookup(word,a,b,c):
    if word[0]==word[1]==word[2]:
        return a!=b
    if word==(1,1,0):
        return (c-b)%3==1
    if word==(1,0,0):
        return a==0 and c==1
    return False
pairs=list(combinations(range(4),2))
tris=list(combinations(range(4),3))
n=0
for w in product(range(2),repeat=4):
    for states in product(*(range(2+w[i]-w[j]) for i,j in pairs)):
        a=dict(zip(pairs,states))
        assert not all(lookup((w[i],w[j],w[k]),a[i,j],a[i,k],a[j,k]) for i,j,k in tris)
        n+=1
print("Three-state example: all",n,"allowed labelled four-point configurations pass.")
for triple in combinations(list(product(range(2),repeat=2)),3):
    assert {(a^c,b^d) for (a,b),(c,d) in combinations(triple,2)} == {(0,1),(1,0),(1,1)}
print("All three-cell subsets of the 2 by 2 grid have a diagonal and both side directions.")
