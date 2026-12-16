"""Read regenerated extremal catalogues. Write a checked spanning tree per order."""
from collections import Counter, defaultdict
from itertools import combinations as C

counts = [0, 0, 0, 1, 1, 1, 1, 4, 6, 2, 20, 40, 4, 138]
sizes = [0, 0, 0, 1, 3, 7, 14, 23, 36, 54, 75, 102, 136, 174]
widths = [0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 1, 1, 3, 1]


def decode(word):
    return tuple(int(c, 16) for c in word)


def encode(xs):
    return ''.join(format(x, 'x') for x in xs)


def classic(a, b, c):
    i, j, k = sorted((a % 3, b % 3, c % 3))
    if i == k:
        return False
    if i == j:
        return (k-i) % 3 == 1
    if j == k:
        return (i-k) % 3 == 1
    return True


def moment(E):
    return sum(d*d for d in Counter(p for t in E for p in C(t, 2)).values())


def rooted(V, E, p):
    # Restrict to unchanged triples, and distinguish the unordered pivot.
    T = {t for t in E if not set(p).issubset(t)}
    D = [[0]*len(V) for _ in V]
    for t in T:
        for a, b in C(t, 2):
            D[a][b] += 1
            D[b][a] += 1
    sig = [(a in p, tuple(sorted((b in p, D[a][b]) for b in V))) for a in V]
    return T, D, sig


def isometry(V, L, R):
    T, D, sig = L
    T1, D1, sig1 = R
    avail = [[b for b in V if sig1[b] == s] for s in sig]
    order = sorted(V, key=lambda x: len(avail[x]))
    f = [-1]*len(V)

    def search(d):
        if d == len(V):
            return tuple(f)
        a = order[d]
        for b in avail[a]:
            if b in f or any(D[a][i] != D1[b][f[i]] for i in order[:d]):
                continue
            if any((tuple(sorted((a, i, j))) in T) !=
                   (tuple(sorted((b, f[i], f[j]))) in T1)
                   for i, j in C(order[:d], 2)):
                continue
            f[a] = b
            ans = search(d+1)
            if ans:
                return ans
            f[a] = -1
    return search(0)


def singles(V, graphs):
    buckets = defaultdict(list)
    seen = set()
    for j, E in enumerate(graphs):
        for p in C(V, 2):
            B = rooted(V, E, p)
            matches = buckets[tuple(sorted(B[2]))]
            for i, q, A in matches:
                if i != j and (i, j) not in seen:
                    f = isometry(V, A, B)
                    if f:
                        yield i, j, f, [q]
                        seen.add((i, j))
            matches.append((j, p, B))


def distances(n, name="distances"):
    for line in open(name):
        order, i, j, d, _, f, *pairs = line.split()
        if int(order) == n:
            assert int(d) == len(pairs)
            yield int(i), int(j), decode(f), list(map(decode, pairs))


def matchings(U):
    if not U:
        yield ()
        return
    for j in range(1, len(U)):
        for tail in matchings(U[1:j]+U[j+1:]):
            yield ((U[0], U[j]),) + tail


def matching_signatures(E):
    # Invariant of the graph left after removing every pair in a perfect matching.
    S = set()
    total = 0
    for M in matchings(list(range(12))):
        total += 1
        partner = [0]*12
        for x, y in M:
            partner[x], partner[y] = y, x
        D = [[0]*12 for _ in partner]
        for t in E:
            if all(partner[x] not in t for x in t):
                for x, y in C(t, 2):
                    D[x][y] += 1
                    D[y][x] += 1
        rows = [tuple(sorted(row)) for row in D]
        S.add(tuple(sorted(tuple(sorted((rows[x], rows[y]))) for x, y in M)))
    assert total == 10395
    return S


def check(n, out):
    V = range(n)
    graphs = [{tuple(sorted(decode(w))) for w in line.split()}
              for line in open(f'{n}.dat')]
    assert len(graphs) == counts[n]
    for E in graphs:
        assert len(E) == sizes[n] and E <= set(C(V, 3))
        assert all(not all(t in E for t in C(q, 3)) for q in C(V, 4))
    score = list(map(moment, graphs))
    standard = {t for t in C(V, 3) if classic(*t)}
    assert len(standard) == sizes[n] and moment(standard) == max(score)
    assert score.count(max(score)) == 1
    ids = range(len(graphs))
    moves = list(distances(n) if n in (7, 9, 12) else singles(V, graphs))
    if n in (7, 9, 12):
        assert [(i, j) for i, j, _, _ in moves] == list(C(ids, 2))
        print('direct costs', n, [len(ps) for _, _, _, ps in moves])
    moves.extend(distances(n, "jumps.txt"))
    comp = list(ids)
    width = 0
    matched = set()
    for i, j, f, ps in sorted(moves, key=lambda e: len(e[3])):
        assert sorted(f) == list(V)
        assert all(len(set(p)) == 2 and set(p) <= set(V) for p in ps)
        change = {t for t in C(V, 3) if (t in graphs[i]) !=
                  (tuple(sorted(f[x] for x in t)) in graphs[j])}
        assert change and all(any(set(p) <= set(t) for p in ps) for t in change)
        if len(set().union(*ps)) == 2*len(ps):
            matched.add((i, j))
        if comp[i] != comp[j]:
            width = len(ps)
            print(n, i, j, encode(f), *map(encode, ps), file=out)
            comp = [comp[i] if c == comp[j] else c for c in comp]
    assert len(set(comp)) == 1 and width == widths[n]
    def ascend(limit):
        reached = {score.index(max(score))}
        while True:
            before = len(reached)
            for a, b, _, ps in moves:
                for i, j in ((a, b), (b, a)):
                    if len(ps) <= limit and i in reached and score[i] >= score[j]:
                        reached.add(j)
            if before == len(reached):
                return len(reached)
    monotone = width + int(n in (10, 13))
    reached = ascend(width)
    assert reached == {10: 17, 13: 129}.get(n, len(ids))
    assert ascend(monotone) == len(ids)
    print(n, len(graphs), width, min(score), max(score),
          'nondecreasing', reached, 'minimum monotone width', monotone, flush=True)
    if n == 12:
        assert score == [2640, 2604, 2592, 2580]
        sigs = list(map(matching_signatures, graphs))
        possible = {(i, j) for i, j in C(ids, 2) if sigs[i] & sigs[j]}
        assert matched == possible == {(0, 2), (1, 3)}
        print('matching signatures', list(map(len, sigs)), sorted(possible))
        for a, b, _, ps in moves:
            if (a, b) in {(0, 1), (2, 3)}:
                assert len(set().union(*ps)) == 3 and len(set(ps)) == 3


with open('trees.txt', 'w') as out:
    for order in range(3, 14):
        check(order, out)
