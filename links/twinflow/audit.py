"""Exact word accounting after the two XOR square completions."""
from collections import Counter
from itertools import product, permutations
V = '0123'
words = [''.join(t) for t in product(V, repeat=3)]
def key(t):
    return ''.join(sorted(t))

# In each of 013 and 023 the two non-03 swaps suffice within each orientation.
for i in '12':
    seq = list(map(''.join, permutations('0'+i+'3')))
    arcs = set()
    for t in seq:
        for k in (0,1):
            pair = t[k:k+2]
            if i not in pair:
                continue
            rev = t[:k]+pair[::-1]+t[k+2:]
            for j in V:
                if j in t and j not in pair:
                    continue
                s = (pair+j if k == 0 else j+pair)
                assert key(s) in {'001','011','002','022','012','113','133','223','233','123'}
            arcs.add((t,rev))
    for t in seq:
        reach = {t}
        for _ in range(6):
            reach |= {y for x,y in arcs if x in reach}
        assert reach == {s for s in seq if (s.index('0')<s.index('3')) == (t.index('0')<t.index('3'))}

# Check which third letters remain in the conditional expectation.
flat = {'001','011','002','022','012','112','122','113','133','123'}
for pair in ('01','02','13'):
    for a,b in permutations(pair):
        for slot in range(3):
            others = []
            for j in V:
                s = (a+b)[:slot] + j + (a+b)[slot:]
                if key(s) not in flat:
                    others.append(key(s))
            assert others == ['023' if pair=='02' else '013']

# Check all choices of the local time direction of 1 and both 03 orders.
for order in ('123','231'):
    for t in ('0'+order,order+'0'):
        for root,targets in (('0','12'),('1','23')):
            sub = ''.join(j for j in t if j in root+targets)
            assert sub[0] == root or sub[-1] == root
        left = [''.join(j for j in t if j != k) for k in '12']
        assert sorted(map(key,left)) == ['013','023']
        assert all((s[0]=='0') == (t[0]=='0') for s in left)

# Root degrees after w2=w3. Track monomials by the sorted pair of other letters.
for i in '12':
    c = Counter()
    for s in words:
        for k in range(3):
            if s[k]!=i or key(s) in flat or s=='111':
                continue
            pair = key((s[:k]+s[k+1:]).replace('3','2'))
            if key(s) in ('013','023'):
                c[pair,'forward' if s.index('0')<s.index('3') else 'backward'] += 1
            else:
                c[pair,'const'] += {'222':-1,'223':1,'233':-1}[key(s)]
    assert {k:v for k,v in c.items() if v} == {('02','forward'):3,('02','backward'):3}
print('PASS: swaps, conditional slots, four orders and both centered degree polynomials')
