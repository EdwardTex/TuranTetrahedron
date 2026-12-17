"""Exact checks on uncompressed links. An edge variable means the link omits that pair."""

from itertools import combinations, product
from pathlib import Path
import subprocess, tempfile


def triangles(n):
    V = range(3 * n)
    edges = {e: i + 1 for i, e in enumerate(combinations(V, 2))}
    terms = []
    for t in combinations(V, 3):
        a, b, c = sorted(x // n for x in t)
        if a == c:
            continue
        all_three = a < b < c
        if not all_three and (c - a != (1 if a == b else 2)):
            continue
        terms.append(([edges[e] for e in combinations(t, 2)], all_three))
    assert len(terms) == (5 * n**3 - 3 * n * n) // 2
    return len(edges), terms


def check(n, charge):
    M, terms = triangles(n)
    var = M
    clauses = []
    for row, tricolor in terms:
        if charge and tricolor:
            var += 1
            row = row + [var]
        clauses.append(row)
    # Searching for a violation, at most M - target - 1 deletions.
    target = (5 * n * n - n) // 2
    cap = M - target - 1
    old = []
    for i in range(1, var + 1):
        new = []
        for j in range(0, min(i, cap + 1)):
            var += 1
            new.append(var)
            if j < len(old):
                clauses.append([-old[j], var])
            clauses.append([-i, var] + ([-old[j - 1]] if j else []))
        if len(new) > cap:
            clauses.append([-new[-1]])
        old = new
    with tempfile.TemporaryDirectory() as root:
        file = Path(root) / "instance.cnf"
        file.write_text(
            f"p cnf {var} {len(clauses)}\n"
            + "".join(" ".join(map(str, r)) + " 0\n" for r in clauses)
        )
        run = subprocess.run(
            ["cadical", "-q", str(file)], capture_output=True, text=True
        )
        assert run.returncode == 20 and "s UNSATISFIABLE" in run.stdout, run.stdout[
            :200
        ]
    print(
        "direct SAT",
        n,
        "allow ABC deletions",
        charge,
        "upper bound",
        target,
        "UNSAT above bound",
        flush=True,
    )


if __name__ == "__main__":
    for n in (1, 2, 3, 4):
        for charge in (False, True):
            check(n, charge)


def extremal_cases():
    for n in range(1, 7):
        A, B, C = [range(i * n, (i + 1) * n) for i in range(3)]
        e = {t: i + 1 for i, t in enumerate(combinations(range(3 * n), 2))}
        L = (
            {e[i, j] for i, j in product(A, B)}
            | {e[i, j] for i, j in product(B, C)}
            | {e[i, j] for i, j in combinations(C, 2)}
        )
        assert len(L) == (5 * n * n - n) // 2
        assert not any(set(row) <= L for row, _ in triangles(n)[1])
        for k in range(1, n + 1):
            block = lambda i: i % n < k
            L = {
                z
                for (i, j), z in e.items()
                if (i // n == j // n and not (block(i) and block(j)))
                or (i // n != j // n and block(i if (j // n - i // n) % 3 == 1 else j))
            }
            violations = [
                tricolor for row, tricolor in triangles(n)[1] if set(row) <= L
            ]
            assert len(violations) == k**3 and all(violations)
            assert len(L) == 3 * (n * (n - 1) // 2 - k * (k - 1) // 2 + n * k)
    print("classical links and all 21 block deletion patterns through m=6 OK")


if __name__ == "__main__":
    extremal_cases()
