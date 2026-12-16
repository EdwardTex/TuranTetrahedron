# Reducing the mass of a balanced cyclic triple to 55%

Anxin Tian and Huiwen Yang · The Hong Kong University of Science and Technology · 16 December 2026

[中文](README.zh.md) · [Ordinary density certificate](../cove/README.md) · [Home](../README.md)

This result assumes a particular structure. The ordinary upper bound is independent of it. The tetrahedron conjecture remains open.

## Model and theorem

In [Extension.lean](Extension.lean) the old side consists of three types of mass $x/3$ each. Its edges are $001,112,220,012$ and their permutations. Draws may repeat types. The new types form any finite set with nonnegative weights $z_i$. Write $Z=\sum_i z_i$ and $a=5/9$.

* The old link $A_i$ of each new type i, possibly with loops, contains no old face as a triangle.
* The set $B_{ij}$ of old colours c for which $ijc$ is a face is independent in $A_i\cap A_j$.
* The cyclically symmetric new-side table $E_{ijk}$ is at most 1. It is at most zero if $B_{ij},B_{jk},B_{ki}$ have a common colour.

For a symmetric Boolean table these restrictions exclude tetrahedra with one, two and three new vertices respectively. The reduction itself places no tetrahedron restriction wholly inside the new side. Count the ordered edges $v_i$ of $A_i$, with a loop contributing once. We have $v_i\le5$. Put $b=\sum_i z_i(5-v_i)$ and define the unnormalised face mass and excess by

$$P(x,z)=a x^3+\frac{x^2}{3}\sum_i z_i v_i+x\sum_{ij}z_i z_j|B_{ij}|+\sum_{ijk}z_i z_j z_k E_{ijk},$$

$$F(x,z)=P(x,z)-a(x+Z)^3.$$

**Reduction theorem** (`Braid.Extension.shrink`). Suppose $x\ge11Z/9$. There exists a vector $0\le y\le z$ componentwise such that, for $Y=\sum_i y_i$,

$$
 F(x,z)+\frac4{27}(x-11Z/9)^2 b\ \le\ F(11Y/9,y).
$$

Positive excess forces $Y>0$. On renormalising, the old side now has mass $11/20$. No stationarity assumption is needed. For $x+Z=1$, assume the normalised densities of these boundary distributions have a common upper bound $U\ge a$. Then `Braid.Extension.boundaryBound` gives

$$P(x,z)+\frac4{27}(x-11Z/9)^2b\le a+(U-a)(20Z/9)^3.$$

The last result takes the boundary bound as a hypothesis. Three arbitrary vertices of a simple graph need not form the prescribed old side.

## Proof map

1. [Masks](Masks.lean) translates the restrictions into finite tests. [Rows](Rows.lean) checks the 26 legal links and up to eight possible subsets per pair in every ordered triple. [Gram](Gram.lean) checks the inner products in [Data](Data.lean) against the actual integer vectors.
2. Given one new root, two independent draws make the expected inner product nonnegative. At $x=11/20,Z=9/20$, [Result](Result.lean) bounds the average old degree excess plus a nonnegatively weighted sum of the new degree excesses. If every new degree is at least $5/9$, the average old degree is at most $5/9$ minus the fraction of nonmaximal links divided by 120000.
3. [Path](Path.lean) and [Scale](Scale.lean) check the cubic expansion along $x\mapsto x-hZ,\ z_i\mapsto z_i(1-h\lambda_i)$, where $0\le\lambda_i\le1$ depends on the link. Holding Z fixed inside the correction gives a nonnegative first variation. Updating Z can only increase the correction for small positive h. [Escape](Escape.lean) subtracts $\varepsilon x$ for arbitrary $\varepsilon>0$ to force strict improvement in the interior. [Cone](Cone.lean) maximises on a compact box intersected with a half-space and removes this perturbation. [Consequence](Consequence.lean) converts back to face mass.
4. [Repair](Repair.lean) and [Sample](Sample.lean) charge the cost of repairing two sets of representatives from a general model. [Layers](Layers.lean) and [Coupling](Coupling.lean) give a separate construction for every positive number of layers. The first two uniform independent layer indices determine the third. Each pair is uniform and independent, and the three pair minima have the same parity. This preserves two-variable averages. The proof does not eliminate general repair costs.

## Replay

Use Lean 4.19.0, Bash and Python 3. The [log](check.log) records timings and axioms. Finite checks use `native_decide`, so the trust base includes Lean's compiler.

```bash
sha256sum -c SHA256SUMS
bash check.sh --cache
```
