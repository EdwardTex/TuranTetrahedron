"""Construct and check a fan subdivision certificate, in exact arithmetic."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path

# The backbone colours are 0,1,2. Each vertex of the fan is an integral ray.
# Scale by 2520, divisible by 9, 15, 21, 4 and 8.
knots = [(0, 1344), (1320, 1344), (1890, 945), (2520, 0)]
indices = list(combinations_with_replacement(range(6), 3))


def triple(a, v):
    x, y, z = a
    return ((2*x*y+z*z+2*y*z)*v[0] + (2*y*z+x*x+2*z*x)*v[1]
            + (2*z*x+y*y+2*x*y)*v[2])


def polynomial(c, d, mask):
    @lru_cache(None)
    def gap(ray):
        a, v = ray[:3], ray[3:]
        b = sum(v)
        r = tuple(a[i] if not (mask >> i & 1) else 0 for i in range(3))
        return (1400*sum(ray)**3 - 2520*triple(a, a)
                - 3*(2520-c)*b*triple(a, (1, 0, 0))
                - 3*c*(triple(r, v) + triple(v, r) + (sum(a)-sum(r))*b*b) - d*b**3)

    @lru_cache(None)
    def polar(u, v, w):
        return (gap(add(add(u, v), w)) - gap(add(u, v)) - gap(add(v, w))
                - gap(add(w, u)) + gap(u) + gap(v) + gap(w))
    return polar


def add(u, v):
    return tuple(a+b for a, b in zip(u, v))


@lru_cache(None)
def length2(u, v):
    return sum((Fraction(a, sum(u)) - Fraction(b, sum(v)))**2 for a, b in zip(u, v))


def build(c, d, mask):
    polar = polynomial(c, d, mask)

    def visit(rays, depth):
        assert depth <= 30
        choices = set()
        for i, j, k in indices:
            if polar(*sorted((rays[i], rays[j], rays[k]))) < 0:
                assert i != k
                choices.update((a, b) for a, b in combinations((i, j, k), 2) if a != b)
        if not choices:
            return '.'
        if not mask and c:
            choices = {pair for pair in choices if all(
                rays[i] != (1, 1, 1, 0, 0, 0) for i in pair)}
        i, j = max(sorted(choices), key=lambda p: length2(rays[p[0]], rays[p[1]]))
        w = add(rays[i], rays[j])
        left = visit(rays[:i]+[w]+rays[i+1:], depth+1)
        right = visit(rays[:j]+[w]+rays[j+1:], depth+1)
        return chr(65+6*i+j)+left+right

    trees = []
    for order in permutations(range(3)):
        rays = [tuple(int(z in order[:i+1]) for z in range(6)) for i in range(3)]
        rays += [tuple(int(z == i) for z in range(6)) for i in range(3, 6)]
        trees.append(visit(rays, 0))
    return trees


if __name__ == '__main__':
    forest = []
    for c, d in knots:
        for mask in range(8):
            if (c == 0 and mask) or (c == 2520 and not mask):
                continue
            trees = build(c, d, mask)
            print(c, d, mask, sum(t.count('.') for t in trees), flush=True)
            forest.extend(trees)
    print('roots', len(forest), 'leaves', sum(t.count('.') for t in forest))
    Path('trees.txt').write_text(''.join(forest)+'\n')
