# Seven-position certificate

Anxin Tian and Huiwen Yang, HKUST · 16 December 2026

[中文证明与复算](README.zh.md) · [Greedy flips in English and Chinese](../sail/Flips.md) · [Home](../README.md) · [Timing](Timing.md)

## Ordinary tetrahedron density

Our computer-assisted upper bound is

$$
\pi(K_4^{(3)})\le U=\frac{2473403111829252283}{4438480544411357263}<0.557263479491.
$$

This applies to arbitrary tetrahedron-free 3-graphs. No orientation or partition is assumed. The gap from $5/9$ is about 0.001707923935. Independent review is welcome. The [previous seven-position bound](../sail/README.md) is archived separately.

## Argument

Take any finite tetrahedron-free 3-graph. Put probability weights on its vertices to maximize the probability $q$ that three independent draws form an edge. Repeated vertices give zero. The uniform distribution shows that an upper bound on $q$ bounds the ordinary asymptotic density.

Draw seven positions independently. For their induced labelled graph G average an affine score $C_G(z)$ over relabellings. Its leading term is the number of faces divided by 35. The other contributions have nonnegative mean at $z=q$.

1. Given the roots, averaging the inner product of two flag vectors on disjoint fresh positions gives a squared norm. Six-position terms ignore one position.
2. A positive-weight vertex has weighted degree $q$ by two-sided variations. A signed root function times the difference of that vertex's two-fresh-position edge indicator and $q$ has mean zero. An independent triple can also supply the mean $q$.
3. For fixed roots, perturb the probabilities by factors $1\pm tf$ where $f$ is a real function of a fresh vertex. Normalize, clear denominators and add the inequalities at both signs. The quadratic term gives $\mathbb E[(q-H(X,Y,Z))f(X)f(Y)]\ge0$.
4. For a nonnegative filter $f$, multiply by $f$ and normalize. Optimality yields $\mathbb E[(q-H(X,Y,Z))f(X)f(Y)f(Z)]\ge0$. The zero-mass case is immediate.

Thus $\mathbb E[q-C_G(q)]\le0$. We use $D=10^9$, $L=557263529$ and $B=2520(200000000)^2D$. For each of the 1,295,600 unlabelled classes the integer checks give

$$
0<l_G=B(L/D-C_G(L/D))<h_G=B(1-C_G(1)).
$$

The affine identity

$$
B(D-L)(z-C_G(z))=zD(h_G-l_G)-(Lh_G-Dl_G)
$$

shows that a value of $q$ above the largest root $(Lh_G-Dl_G)/(D(h_G-l_G))$ would make every residual positive. That contradicts the mean inequality. The maximum is $U$. Row 145, counted from zero, attains it. This is a witness for the certificate, not a construction of that density.

The tight graph has just the triples $056,146,236$. Run `python3 witness.py` to recompute its two slacks and fraction from the raw factors using all 5,040 permutations, with only the Python standard library.

## Verification

[Tide.tetrahedronDensity_le](formal/Finish.lean) bounds the limsup of the supremal ordinary densities. Its statement has no unresolved hypotheses. [Extremal.lean](formal/Extremal.lean) uses symmetric 0–1 adjacency tensors with zero on repetitions and a vanishing product on each four-tuple. The denominator counts ordered triples of distinct vertices. No assumption about convergence of extremal densities enters the conclusion.

* [Concrete](formal/Concrete.lean) proves `Decomposes concreteRow` for the actual score. [PieceEq](formal/PieceEq.lean) relates the efficient integer implementation to this definition. The sum over all 5,040 permutations doubles the two endpoint numerators compared with the 2,520 normalization above.
* [Coverage](formal/Coverage.lean) checks all $2^{20}$ six-position masks and $964\cdot 2^{15}$ extensions. [RawPrice](formal/RawPrice.lean) uses packed natural numbers and kernel reduction to prove the inequalities on the whole table. [OrbitMatch](formal/OrbitMatch.lean) connects the permutation sums to the decoded integers. [Finish](formal/Finish.lean) derives `Priced concreteRow` and the final bound.
* The finite coverage and permutation sweeps use `native_decide`. This relies on Lean's compiler, including the Lean modules compiled locally by [orbit_build.sh](formal/orbit_build.sh). See the [axiom report](theorem.log). External programs generate data and hints. Their outputs are checked in Lean. The [independent C++ audit](formal/audit_concrete.cpp) supplies an extra check.
* [Drift](formal/Drift.lean) checks scalar gain inequalities for the randomized argument. [drift.py](drift.py) evaluates the four-vertex example. The full randomized algorithm is a separate mathematical argument and is not needed for the bound.

## Reproduction

Use Linux x86-64, Bash, Make, G++ 13 with OpenMP, Python 3.12 with NumPy 1.26.4 and Lean/Lake 4.19.0. Start in this directory. Use the first command group for a quick review. The numerical replay includes a compiled Lean checker and kernel arithmetic on the tight row.

```bash
sha256sum -c SHA256SUMS
python3 -B witness.py
python3 -B drift.py
OMP_NUM_THREADS=8 bash replay.sh
```

For the formal theorem, first install the pinned Mathlib dependency and obtain its cache. Then run the second command. The script builds in temporary storage. This is a substantial computation. `ORBIT_JOBS` controls parallelism across 112 groups. Budget several GB per worker, plus space for the build and catalogue. Reducing the number of workers trades time for memory.

```bash
bash formal/check.sh --cache
TIDE_AUDIT=2 ORBIT_JOBS=4 OMP_NUM_THREADS=8 bash replay.sh
```

`TIDE_AUDIT=1` stops at the [conditional assembly](formal/Assembly.lean) with the last equality checked by C++ instead of the Lean sweep. [Numerical replay](replay.log) · [Analytic proof](formal.log) · [Intermediate checks](full.log) · [Full theorem](theorem.log).

## Inputs and attribution

We use [Brian Daley's Step 3, commit 55621b5](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c) for the catalogue, base factors and two implementations of row evaluation. The included [upstream licence](upstream/LICENSE) applies to that code and data. The replay expands the validation set of the second implementation to all rows in a temporary copy. The 16 filters and initial signed coefficients come from our [affine work](../affine/README.md).

`verify.py` reads the base integer factors, multiplies them by 10 and scales the signed coefficients by 100. `delta.xz` contains little-endian signed 64-bit corrections, first 63 signed coefficients, then the factors of 36 blocks in row-major order. Gram matrices are integer products. The optional two-root branch is zero. The current threshold is in `threshold`. The earlier threshold in `proof.json` identifies the base input. No floating-point optimizer is required to verify the result.
