# Weighted Fon-der-Flaass models with face deletions

**Anxin Tian and Huiwen Yang** · The Hong Kong University of Science and Technology (HKUST) · 15 December 2026

[中文说明](README.zh.md) · [Repository home](../README.md) · [Lean imports](GeneralizedFDF.lean) · [Axiom audit](Audit.lean)

**Open target.** Does every finite weighted orientation with a binary face table satisfying the conditions below have density at most $5/9$? [GeneralizedFDF.Conjecture](GeneralizedFDF/Model.lean) defines this proposition. This project proves several cases and a necessary condition on any counterexample. Solving the target would still leave the problem of treating ordinary tetrahedron-free 3-graphs without such a representation.

## Model

Take a finite type set with nonnegative weights summing to one. Between any two types allow one directed arc or no arc. Loops and opposite pairs of arcs are forbidden. Sample positions independently **with replacement**. Two positions with the same type have no arc between them.

A symmetric table $H(x,y,z)$ takes values in $[0,1]$. A triple must have value zero if some position has no incident arc, or if some position points to both others. Even on the remaining candidate triples we allow partial or complete deletion. On every four positions, including repetitions, require

$$
H(x,y,z)+H(y,z,t)+H(z,t,x)+H(t,x,y)\le3.
$$

For binary values this rules out a tetrahedron. For fractional values it limits the total retained mass. The density is $p=\mathbb E H(X,Y,Z)$.

[Flynn Bettens's preprint on the original FDF problem](https://doi.org/10.5281/zenodo.24508905) reports the asymptotic lower bound $4/9$ for the covering hypergraph, equivalently the upper bound $5/9$ for its complement, under the exclusion of induced directed four-cycles. See also [Razborov](https://arxiv.org/abs/1008.4707). Here an induced directed four-cycle is allowed. Its four candidate faces must lose at least one unit of mass in total. We claim no priority.

## What Lean proves

Write $M(x,y)$ for the missing-pair indicator, $b(x)=\mathbb E_Y M(x,Y)$ and $\beta=\mathbb E b(X)$. Thus $1-\beta$ is the probability of adjacency in either direction. Define

$$
g=\mathbb E[M(X,Y)M(X,Z)(1-M(Y,Z))],
$$

$$
D=\mathbb E[M(X,Z)\mathbf{1}_{X\to Y}\mathbf{1}_{Y\to Z}(1-H(X,Y,Z))].
$$

Here $g$ measures a failure of transitivity of missing pairs. $D$ charges deleted mass on induced two-step directed paths in the displayed order.

| File and theorem | Statement |
|---|---|
| [Model](GeneralizedFDF/Model.lean) · `counting`, `budget_with_gap`, `envelope` | Bounds on $p$ from weighted counting, retaining deletion and transitivity losses |
| [Model](GeneralizedFDF/Model.lean) · `dense` and [Sharp](GeneralizedFDF/Sharp.lean) · `sparse`, `loss_suffices` | $p\le5/9$ if $\beta\le1/3$, $\beta\ge11/21$, or $6D+2g\ge1/63$ |
| [Multipartite](GeneralizedFDF/Multipartite.lean) · `multipartite_bound` | $p\le5/9$ if missing pairs are transitive, so the underlying graph is complete multipartite |
| [Support](GeneralizedFDF/Support.lean) · `zero_gap_bound` | $g=0$ suffices. Zero-weight types may violate transitivity |
| [Sharp](GeneralizedFDF/Sharp.lean) · `GeneralizedFDF.sharp` | A binary cyclic example on three equally weighted types has $\beta=1/3$ and $p=5/9$ |

The upper bounds also hold for fractional tables. Combining the centered quadratic estimate with the positive-support reduction gives [`counterexample_constraints`](GeneralizedFDF/Support.lean). Any violation satisfies all of

$$
\frac13<\beta<\frac{11}{21},\qquad g>0,\qquad
\frac74\left(\beta-\frac37\right)^2+6D+2g<\frac1{63}.
$$

These conditions do not prove the open target.

## A five-type separation

[GeneralizedFDF.separation](GeneralizedFDF/Separation.lean) exhibits a binary table on five equally weighted types that no valid table retaining every candidate face can cover **on the same type set**. The covering table may choose its own orientation and weights. The comparison is pointwise, including triples with repeated types.

Take the directed cycle $0\to1\to2\to3\to0$ and the two additional arcs $1\to4\to3$. Retain every $xxy$ with $x\to y$ and the four distinct-type triples $012,013,023,134$. Repeated-type faces force the six arcs in a potential cover. Faces $134$ and $013$ rule out the two directions between 1 and 3. A full table must then retain $123$, completing a tetrahedron on $0123$. This argument leaves representations on refined type sets open.

## Why the multipartite case works

[Pivot.Board.compensation](GeneralizedFDF/Compensation.lean) concerns an orientation of a complete bipartite graph. Give its vertices nonnegative weights, with total weight at least $L/2$ on each side for $L>0$. Write $d_x$ for the weight of the out-neighbors of $x$. Assign each directed path $x\to y\to z$ a cost $c_{xyz}\in[0,1]$. On every directed four-cycle, the costs of its four consecutive paths must sum to at least one. Then

$$
\sum_x w_x\max(L-d_x,0)^2+
2\sum_{x\to y\to z} w_xw_yw_z c_{xyz}\ge L^3/4.
$$

For two distinct parts of masses $a,b>1/3$, [Parts.heavy](GeneralizedFDF/Multipartite.lean) uses the deleted face fractions as costs with $L=a+b-2/3$. The theorem gives

$$
p+\frac34(a+b-2/3)(a-b)^2\le5/9.
$$

The auxiliary lemma `Pivot.Board.two_heavy` assumes a loss estimate and a density estimate. The multipartite proof supplies these estimates from the model.

## Build and audit

Use Git, Bash and Lean 4.19.0 with Lake. The checked-in [manifest](lake-manifest.json) pins Mathlib and its dependencies. From the repository root, run

```bash
cd generalized-fdf
./verify.sh --cache
```

The first run needs network access to fetch dependencies and the relevant Mathlib cache. With dependencies in place, run `./verify.sh`. It builds the library and invokes `lake env lean Audit.lean`. The audit checks the transitive axiom dependencies of all safe declarations in the imported project modules. It fails on anything outside `propext`, `Classical.choice`, and `Quot.sound`. It regenerates all three home-page SVGs from the [checked examples](GeneralizedFDF/Illustrations.lean) with [Render.lean](Render.lean) and compares them byte for byte. It also prints the open proposition and the axiom lists of selected results. The separate [ordinary-density certificate](../fusion/README.md) has its own verification procedure.

[Verification log](verify.log) · A clean rebuild of this project with the pinned dependencies already cached took 102.646 seconds on Linux x86-64, including the audit of 345 safe declarations on 15 December 2026.
