# Seven-position certificate

Anxin Tian and Huiwen Yang, HKUST · 16 December 2026

[中文证明与复算](README.zh.md) · [Greedy flips in English and Chinese](../sail/Flips.md) · [Home](../README.md)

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

## Reproduction

Use Linux x86-64, Bash, GNU tools, Git, Make, G++ 13 with OpenMP, Python 3.12 with NumPy 1.26.4, Lean and Lake 4.19.0. From this directory run

```bash
sha256sum -c SHA256SUMS
OMP_NUM_THREADS=8 bash replay.sh
bash formal/check.sh --cache
```

The last command requires network access for the first Mathlib setup. Omit `--cache` when the pinned dependency and its compiled modules are available. The integer replay builds in a temporary directory and uses about 1 GB of working space. [Replay log](replay.log) · [Lean audit](formal.log). Timings vary with hardware.

## Verification boundary

* [Check.lean](Check.lean) checks the two integers on row 145 in the Lean kernel. Its compiled program reads every row, verifies positivity and cross multiplication, and checks that row 145 matches. [Bound.lean](Bound.lean) verifies the scalar arithmetic.
* [Transfer.lean](formal/Transfer.lean) proves the analytic reduction `Tide.tetrahedron_of_rows` **under two explicit hypotheses**. `Priced` requires the row inequalities on every free seven-position input. `Decomposes` requires an expansion of the expected score for the same row function.
* Catalogue coverage, row generation and the correspondence between concrete arrays and that expansion rely on external computation and the argument above. The complete unconditional bound has no end-to-end Lean proof here.

## Inputs and attribution

We use [Brian Daley's Step 3, commit 55621b5](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c) for the catalogue, base factors and two implementations of row evaluation. The included [upstream licence](upstream/LICENSE) applies to that code and data. The replay expands the validation set of the second implementation to all rows in a temporary copy. The 16 filters and initial signed coefficients come from our [affine work](../affine/README.md).

`verify.py` reads the base integer factors, multiplies them by 10 and scales the signed coefficients by 100. `delta.xz` contains little-endian signed 64-bit corrections, first 63 signed coefficients, then the factors of 36 blocks in row-major order. Gram matrices are integer products. The optional two-root branch is zero. The current threshold is in `threshold`. The earlier threshold in `proof.json` identifies the base input. No floating-point optimizer is required to verify the result.
