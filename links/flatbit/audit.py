"""Finite checks for the four-letter arguments. Uses exact integers and fractions."""
from itertools import product, permutations
from collections import Counter
from fractions import Fraction as F

def key(w):
    return ''.join(sorted(w))

# All ordered 012 words enter the 12 row at one of its six positions.
covered = set()
for pattern in permutations('12*'):
    sub = [''.join(pattern).replace('*', k) for k in '0123']
    assert list(map(key, sub)) == ['012','112','122','123']
    covered.add(sub[0])
assert len(covered) == 6
for pattern in ('*21','2*1'):
    for j in '0123':
        w = pattern.replace('*',j)
        if j=='3':
            assert w.index('3')<w.index('1')
        else:
            assert key(w) in ('012','112','122') and w!='212'
for side in ('03','30'):
    words = [w for w in map(''.join, permutations('013')) if w.replace('1','')==side]
    for w in words:
        for k in [0,1]:
            if '1' in w[k:k+2]:
                assert w[:k]+w[k:k+2][::-1]+w[k+2:] in words
    assert len(words)==3

# Every 023 word extends to one on which both sources have neighbors on
# just one side. The other two faces share only 03.
for order in permutations('023'):
    t = ''.join(order)
    w = '1'+t if t.index('2')<t.index('0') else t+'1'
    assert w.replace('1','') == t
    for i,j,k in ('012','123'):
        assert (w.index(i)<w.index(j)) == (w.index(i)<w.index(k))

# Mode I. Centered degree monomials. The 023 coefficient is g, and
# u,v are the mean coefficients of 223 and 233 over their permutations.
for root in '12':
    tally = Counter()
    tags = {'013':'f','023':'g','223':'u','233':'v','222':'neg'}
    for word in map(''.join, product('0123',repeat=3)):
        for i in range(3):
            if word[i] != root:
                continue
            k = key(word)
            if k not in tags:
                assert k in ('001','002','011','012','022','111','112','113','122','123','133')
                continue
            tally[tags[k],key(word[:i]+word[i+1:])] += 1
    assert tally == ({('f','03'):6} if root=='1' else
                     {('g','03'):6,('neg','22'):3,('u','23'):6,('v','33'):3})

# Mode II. Activity changes at 1. A corrected table is 2H-1+sigma*tau
# when both incident states are active. The same target on the same
# side has H_00=H_10=H_01=1, H_11=0, where 0 means inactive.
def mixed(h,sign):
    a,b,c,d = h
    return 2*(d-c-b+a)+sign
assert mixed((1,1,1,0),1) == -1
assert {mixed(h,s) for h in product((0,1),repeat=4)
        for s in (-1,1) if abs(mixed(h,s))<=1} == {-1,1}

# The integer argument uses only the change in one earlier/later slot,
# even if some targets on that side are always active.
slotwords = ('012','021','013','031')
for rev0,rev1 in product((False,True),repeat=2):
    def side(word,k):
        return int(word.index(k)<word.index('1'))^rev1
    slots = [(int(max(w)),side(w,max(w))) for t in slotwords
             for w in [t[::-1] if rev0 else t]]
    assert sorted(slots) == [(2,0),(2,1),(3,0),(3,1)]
    for full in product((0,1),repeat=4):
        # A grid is not needed for the proof; it checks the counting
        # with both orientations and every choice of full columns.
        for nums in product(range(1,5),repeat=full.count(0)):
            ns = iter(nums)
            r = {c:F(1) if f else F(next(ns),5) for c,f in zip(slots,full)}
            if any(sum(r[k,s] for k in (2,3))%1 for s in (0,1)):
                continue
            for slope in (-2,0,2):
                assert sum(slope*r[c] for c in slots if r[c]!=1)%1 == 0
# Regression: the first two real inequalities alone are compatible.
p,d = F(1,9), F(1,4)
assert 16*p <= 3-4*d and 16*p <= 2+12*d
print('PASS: six placements, extensions, rooted monomials, parity, side sums')
print('Earlier scalar test admits p=1/9, d=1/4; it cannot certify the result.')
