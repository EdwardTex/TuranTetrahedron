# Moving among extremal tetrahedron-free triple systems

[中文证明与计算细节](README.zh.md) · [Weighted perturbations in Chinese](Split.zh.md) · [Reproduction log](verification.log) · [Recovering the ordered family](../rows/README.md)

A move of width at most $w$ preserves the number of faces and tetrahedron-freeness. After relabelling, every changed triple must contain one of at most $w$ selected pairs. Pairs may overlap. Put $M=\sum_{x<y}d(x,y)^2$.

| Order | 3–6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum width for connectivity of extremal classes | 0 | 2 | 1 | 3 | 1 | 1 | 3 | 1 |
| Minimum width for nondecreasing paths in $M$ to the cyclic construction | 0 | 2 | 1 | 3 | 2 | 1 | 3 | 2 |

These are computations on the [regenerated catalogues](../compensation/enumerate.cpp). At each order the cyclic construction uniquely maximizes $M$ among face maximizers. On 12 vertices even an arbitrary matching of selected pairs leaves two components.

For the ordered family of $k$ three-vertex rows with signs $s_i$, the deficit in $M$ relative to the constant word is exactly

$$
12\sum_{1\le p<q\le k}(p-1)(2(k-q)+1)\mathbf1_{s_p\ne s_q}.
$$

After aligning the first row for free, flipping either the first or the second run always allows a strict improvement unless the signs agree. The width can grow with $k$. On 15 vertices the eight normalized words with 275 faces form two closed four-cycles under moves of width at most three, even allowing extra faces and arbitrary destinations. This check does not determine the 15-vertex extremal number.

The [split comparison](Split.zh.md) tests a simultaneous perturbation of three rows and the weights. It detects an improvement in the [eleven-type example](../flips/Joint.md) despite a strictly negative original Hessian on the tangent space. The resulting density is still below $5/9$. The ordinary density problem remains open here.

Run `bash trade/verify.sh` from the repository root with GNU C++17, Python 3 and the Lean 4.19.0 Mathlib environment of the fusion project. Lean checks the local truth tables, scalar identities, inequalities and the eleven-type witness. C++ and Python check the finite catalogues, paths and closure. The [full argument](README.zh.md) separates these computations from the general counting proofs.

Related work includes [Balogh, Clemen and Lidický on codegree squares](https://arxiv.org/abs/2108.10408) and [Frohmader on constructions](https://arxiv.org/abs/0806.4208).
