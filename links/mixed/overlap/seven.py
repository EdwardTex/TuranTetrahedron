"""Two exact finite obstructions. No SAT or numerical libraries required."""
from itertools import combinations, permutations, product

V = range(7)
edges = set(combinations(V, 2))
H = {tuple(sorted(map(int, s))) for s in
     "210 320 321 410 430 431 432 520 521 530 531 540 541 542 610 621 630 632 640 642 651 653 654".split()}
J = H - {(0, 2, 3)}
assert len(H) == 23 and len(J) == 22
assert all(not H.issuperset(combinations(t, 3)) for t in combinations(V, 4))

def allowed(i, j):
    return not any(i in X and j in X for X in ({1, 2}, {1, 3}, {0, 3, -2}))

def search(graph, values):
    # Each unordered pair takes one signed state, read at its smaller end.
    # A link edge gives a binary restriction on the two incident states.
    adj = {p: [] for p in edges}
    for t in sorted(graph):
        for x, y, z in permutations(t):
            p = min(x,y), max(x,y)
            q = min(x,z), max(x,z)
            adj[p].append((q, {i: {j for j in values if
                allowed(i if x<y else -i, j if x<z else -j)} for i in values}))
    nodes = 0
    def visit(dom):
        nonlocal nodes
        nodes += 1
        if not dom:
            return True
        p = min(dom, key=lambda x: (len(dom[x]), -len(adj[x]), x))
        for i in sorted(dom[p]):
            nxt = dom.copy()
            del nxt[p]
            for q, table in adj[p]:
                if q in nxt:
                    nxt[q] = nxt[q] & table[i]
                    if not nxt[q]:
                        break
            else:
                if visit(nxt):
                    return True
        return False
    assert not visit(dict.fromkeys(edges, values))
    print(len(graph), 'faces,', len(values), 'states, impossible, nodes', nodes)

search(J, {-1,0,1})
search(H, set(range(-3,4)))

# Three clones of each type, a common directed triangle inside each fibre.
A = [20,33,18,5,40,12,37]
D = [20,1,18,3,40,8,36]
U = list(product(V, range(3)))
def out(x, M):
    i,j = x
    return {y for y in U if M[i] >> y[0] & 1} | {(i, (j+1)%3)}
def face(x,y,z):
    return tuple(sorted([x[0], y[0], z[0]])) in J

for x in U:
    a, d = out(x,A), out(x,D)
    assert x not in a|d
    assert all(x not in out(y,A)|out(y,D) for y in a|d)
    b = {y for y in U if y not in a and x not in out(y,D)}
    assert len(a) >= len(b)
    assert len(d-a) <= 32*len(a&d)
    assert all(not face(x,y,z) for X in (a,b,d) for y,z in product(X,repeat=2))
assert any(out(x,D)-out(x,A) for x in U)
print('21 vertices, valid double orientation, D-only arcs present')
