"""Try replacing one entire codegree neighborhood at fixed cardinality."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from inspect_links import count_six


def score(E):
    return sum(d*d for d in Counter(p for t in E for p in combinations(t, 2)).values())


def occurrences(E):
    kinds = Counter()
    for x in range(13):
        L = {tuple(y for y in t if y != x) for t in E if x in t}
        count_six([y for y in range(13) if y != x], L, E, kinds)
    return sum(kinds.values()) - kinds[None]


def swaps(E):
    def t(x, y, z):
        return tuple(sorted([x, y, z]))
    for a, b in combinations(range(13), 2):
        W = set(range(13)) - {a, b}
        A = {c for c in W if t(a, b, c) in E}
        forbidden = [(u, v) for u, v in combinations(W, 2)
                     if t(a, u, v) in E and t(b, u, v) in E]
        for B in combinations(sorted(W), len(A)):
            if set(B) == A or any(u in B and v in B for u, v in forbidden):
                continue
            F = (E - {t(a, b, c) for c in A}) | {t(a, b, c) for c in B}
            yield score(F)-score(E), (a, b), sorted(A-set(B)), sorted(set(B)-A), F


if __name__ == "__main__":
    lines = Path("13.dat").read_text().splitlines()
    for row in Path("roots.txt").read_text().splitlines()[1:]:
        n, i, *_, f = map(int, row.split())
        if f == 0:
            continue
        assert n == 13
        E = {tuple(sorted(int(x, 16) for x in t)) for t in lines[i].split()}
        assert occurrences(E) == f
        moves = list(swaps(E))
        win = []
        for delta, pair, old, new, F in moves:
            if occurrences(F) == 0:
                assert len(E) == len(F)
                assert all(any(t not in F for t in combinations(Q, 3))
                           for Q in combinations(range(13), 4))
                win.append((delta, pair, old, new))
        print(i, f, len(moves), len(win), max(win, default=None), flush=True)
