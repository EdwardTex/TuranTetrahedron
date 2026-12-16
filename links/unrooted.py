"""Count unrooted patterns by checking every induced seven-set against complete orbits."""
from itertools import combinations
from pathlib import Path
from seven import cases, masks, bits

orbit = {}
for name, arcs in cases.items():
    for code in masks(name, arcs):
        assert code not in orbit
        orbit[code] = name
assert len(orbit) == 7*15*27
local_bits = [tuple(sorted(t)) for t in bits]
all_rows = [list(map(int, row.split())) for row in Path("roots.txt").read_text().splitlines()[1:]]
total = 0
for n in range(7, 14):
    data = Path(f"{n}.dat").read_text().splitlines()
    lookups = [[(W[i], W[j], W[k]) for i, j, k in local_bits] for W in combinations(range(n), 7)]
    for idx, line in enumerate(data):
        H = {tuple(sorted(int(a, 16) for a in tr)) for tr in line.split()}
        found = []
        for triples in lookups:
            mask = sum(1 << i for i, t in enumerate(triples) if t in H)
            if mask in orbit:
                found.append(orbit[mask])
        expected, = [r[-1] for r in all_rows if r[:2] == [n, idx]]
        assert found == ["order"] * expected
        total += len(found)
assert total == 10
print("PASS independent unrooted count on all seven-subsets:", total)
