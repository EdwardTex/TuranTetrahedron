"""Generate the 15-vertex inputs, check moment and edit formulae independently."""
from collections import Counter
from itertools import combinations as C, product


def edges(signs):
    def arc(i, j):
        return (j-i) % 3 == signs[min(i, j)//3] % 3

    def face(i, j, k):
        return (len({i % 3, j % 3, k % 3}) > 1 and
                not any(arc(a, b) and arc(a, c)
                        for a, b, c in ((i, j, k), (j, k, i), (k, i, j))))
    return {t for t in C(range(3*len(signs)), 3) if face(*t)}


def moment(E):
    return sum(d*d for d in Counter(p for t in E for p in C(t, 2)).values())


def check(k, out):
    scores = {}
    for s in product([1, -1], repeat=k):
        E = edges(s)
        assert len(E) == (5*k**3 - 3*k*k)//2
        gap = 12*sum(i*(2*(k-j)-1) for i, j in C(range(k), 2) if s[i] != s[j])
        scores[s] = moment(E)
        assert scores[s] + gap == scores[(1,)*k]
        if k == 5 and s[:2] == (1, 1):
            assert not any(all(t in E for t in C(q, 3)) for q in C(range(15), 4))
            print(*(''.join(format(x, 'x') for x in t) for t in sorted(E)), file=out)
    for s in scores:
        r = next((i for i, x in enumerate(s) if x != s[0]), k)
        if r == k:
            continue
        p = tuple([-s[0]]*r) + s[r:]
        if scores[p] < scores[s]:
            q = next((i for i in range(r, k) if s[i] == s[0]), k)
            assert scores[(s[0],)*q+s[q:]] > scores[s]
        if k == 6 and s == (1, 1, -1, 1, 1, 1):
            assert (scores[s], scores[p]) == (14388, 14364)
        if k <= 6:
            def relabel(x):
                return x if x >= 3*r else x//3*3 + (x+s[0]) % 3
            E1 = edges(p)
            origin = edges(s)
            diff = [t for t in C(range(3*k), 3)
                    if (t in origin) != (tuple(sorted(map(relabel, t))) in E1)]
            assert len(diff) == 3*r*(r-1)*k
            for t in diff:
                assert any(a % 3 == b % 3 and b < 3*r for a, b in C(t, 2))
    print('word length', k, 'cases', len(scores), 'scores', min(scores.values()), max(scores.values()))


with open('word15.dat', 'w') as output:
    for size in range(1, 9):
        check(size, output)
