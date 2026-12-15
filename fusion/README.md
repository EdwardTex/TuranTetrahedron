# Joint seven- and eight-position certificate

Anxin Tian and Huiwen Yang, HKUST · 15 December 2026

For ordinary edge density our computer-assisted bound is

$$
U=\frac{6053530130996449121662107919173531119}{10859130661642128402938056554572409752}
=0.55745992194194929691928\ldots
$$

The [proof and reproduction notes in Chinese](20261215_Fusion.md) give all scales, the indexing convention and the argument for the exterior cases. The gap to $5/9$ is about $0.00190436638639$. We have no claim to priority. A smaller number, 0.55733, is reported as a private communication in [Lidický and Volec, Table 2 and reference 30](https://arxiv.org/pdf/2610.33850#page=4).

## Replay

From this directory, with Linux x86-64, GNU coreutils, G++ 13 or compatible, Python 3.12, NumPy 1.26.4 and Lean 4.19.0 on PATH, run

~~~bash
sha256sum -c --quiet SHA256SUMS
OMP_NUM_THREADS=16 bash prepare.sh
bash check.sh
lean Budget.lean
bash formal/verify.sh
~~~

The last command uses Lake, git and internet access to fetch pinned Mathlib dependencies. The numerical replay uses the bundled inputs and needs no optimizer. Keep assertions enabled. The two computational stages can be run independently. Both are required to audit the bound. [Catalog replay](catalog.log) and [eight-position replay](full.log) took 107.234 and 103.039 seconds respectively on the test machine with 56 OpenMP threads. [The Mathlib file](formal-replay.log) took 7.436 seconds with dependencies cached.

## Mathematical argument

Maximize the cubic probability of an edge in three independent draws on the simplex of vertex weights. Call its value $q$. A repeated original vertex gives a nonedge. Varying the weights by factors $1+t f$ gives stationarity and a second-order inequality. Nonnegative reweighting, and squares of conditional means of independent extensions, give two more families of inequalities.

The [base](base/README.md) uses two endpoint scans of a common affine residual. A seven-position row has integer entries $A,B$ with $B>0$ and $\mathbb E(A-qB)\ge0$. The expectation includes 105 degree corrections and additional squares. For an eight-position sample, sum these entries over all eight deletions. Add the corrections $CP,CQ$ with $C=471\cdot10^{32}$ and $\mathbb E(P-qQ)\ge0$. Write the resulting pair as $N,D$. It suffices to have $D>0$ and $N\le UD$ for each possible row, since $q\mathbb E D\le\mathbb E N$.

The cut on the uncorrected seven-position entries keeps 3,089 classes out of 1,295,600. When all eight deletions are inside, the maximum ratio occurs once among 5,075 classes, at zero-based row 1147. When at least one is outside, the computation charges its slack conservatively. A bound using only maxima covers zero or one inside deletion. With at least two inside, [outer.cpp](outer.cpp) glues two inside deletions over six common positions and checks the resulting possibilities. A collision in the exterior lookup can only lower the credit.

## Formal verification boundary

* [Transfer.lean](formal/Transfer.lean) proves the real-valued simplex maximum, cubic expansion and variations, validity of the four correction families, weighted aggregation, uniform sampling identity, and limit transfer. The kernel theorem `Fusion.tetrahedron_of_rows` uses actual symmetric, zero-diagonal, tetrahedron-free adjacency tensors. It proves that samples with replacement remain tetrahedron-free, their product probabilities sum to one, and the limiting ordinary density of any converging sequence obeys the bound **provided that** a single row function satisfies two hypotheses. `Priced` asks for positivity and the upper inequality on every labelled eight-position input. `Decomposes` asks for an exact expansion of the mean residual into the four families throughout every simplex. Constructing the specific row function and proving both hypotheses in Lean remain open. The executable data checks below do not supply proof terms for these hypotheses.
* [Catalog.lean](Catalog.lean) reads the two slacks and the mask for each of the 1,295,600 rows and independently rebuilds the cut and checks 31,154 discounted exterior entries. [Fusion.lean](Fusion.lean) recomputes the seven-position corrections on the cut and checks the 5,075 interior rows using exported six-position scores and rooted coefficients. These are compiled Lean programs. [Budget.lean](Budget.lean) gives separate kernel proofs of scalar inequalities.
* Enumerating all inputs up to isomorphism, generating the endpoint slacks, translating graph samples to the coefficient identity, and checking the exterior joins still use mathematical arguments and Python or C++. This is a partial Lean formalization. An unconditional Lean kernel proof of this Turán bound remains open in this repository.

## Provenance

The [base verifier](base/upstream/) is from [Brian Daley, commit 55621b5](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c) under its [MIT license](base/upstream/LICENSE). The [delta](base/delta.xz) and [base verifier instructions](base/verify.py) specify the changed inputs. See the [root attribution](../README.md) for prior work including Jeong et al. The comparison with the earlier affine proof is numerical. Contributors to the underlying methods have not been asked to endorse this result.
