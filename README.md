# Turán's tetrahedron problem and generalized Fon-der-Flaass models

**Anxin Tian and Huiwen Yang**<br>
The Hong Kong University of Science and Technology (HKUST)<br>
17 December 2026

[中文说明](README.zh.md) · [Ordinary density certificate](cove/README.md) · [Generalized FDF in Lean](generalized-fdf/README.md)

## [研究导航与阶段总结 · Research guide in Chinese](guide/README.md)

**17 December 2026.** The conjecture remains open. The [Lean upper bound](cove/formal/Finish.lean) gives $5/9 \le \pi(K_4^{(3)}) < 0.557248268844$. We have no construction above $5/9$.

|Start here|Reading paths|
|---|---|
|Upper bounds|[20 milestones](guide/Bounds.zh.md) · [Exact fractions](guide/Fractions.zh.md) · [Related proofs](guide/Related.zh.md)|
|Examples and counterexamples|[218 small extremizers](guide/Examples.zh.md) · [Data and examples](guide/examples/README.md) · [Construction searches](guide/HistoryModels.zh.md) · [Failed approaches](guide/README.md#已经排除了哪些捷径)|
|Common structure|[Joint flips](guide/Flips.zh.md) · [Balanced windows and five-point moves](guide/Balance.zh.md) · [Codegree spectra](guide/Structure.zh.md)|
|Verification|[Reports and Lean sources](guide/Files.zh.md) · [Historical modules](guide/history/README.md) · [Full Cove proof in English](cove/README.md)|

## Four points, three questions

Write A, B, C and D on a sheet of paper. Circle any three letters to pick a **face**. Order does not matter, so ABC and CBA are the same face. Four points give four possible faces. Together they form a **tetrahedron**, a triangular pyramid.

All three pictures keep the same three faces. See if you can explain why ACD is missing each time. The left panel shows the four points. The right panel checks the faces one by one. **Green ✓ means kept. Orange × means left out.**

### 1. Turán’s tetrahedron conjecture · Pick the faces yourself

![The three faces ABC, ABD and BCD meet at B. The back face ACD is missing.](generalized-fdf/figures/turan.svg)

Imagine B as the tip of a pyramid pointing toward you. Once you pick ABC, ABD and BCD, adding the back face ACD would close the pyramid. You can keep at most three faces here.

**What do we want to prove?** Take a large set of points. **Every four points must be missing at least one face.** What fraction of all triples can we keep as the number of points grows?

The conjectured limit is $5/9$, about **55.6%**. Why did we get $3/4$ above? With four points there is just one group to check. With many points each face belongs to many groups of four, and all of them must pass the test at once.

### 2. The Fon-der-Flaass (FDF) conjecture · Let arrows pick the faces

Between any two points draw one arrow or leave the pair blank. The original problem forbids a cycle of four arrows with both diagonals blank. To compare it with the first question, we count the faces we keep.

**Look at just three points at a time.** Every point must touch an arrow, and no point may send arrows to both of the others. Keep the face exactly when it passes both tests.

![ABC and BCD form directed triangles. In ABD both arrows point to B. In ACD both arrows start at C.](generalized-fdf/figures/fdf.svg)

- ABC and BCD each form a loop of three arrows. Keep both.
- In ABD, A and D both point to B. Two arrows may end at the same point, so keep ABD.
- In ACD, C points to both A and D. The second test rules it out automatically.

**What do we want to prove?** In the limit the arrows keep at most $5/9$ of all triples. The original convention counts the faces left out, so the same target is at least $4/9$. [Bettens’s preprint](https://doi.org/10.5281/zenodo.24508905) reports a proof of the original problem.

**Where does $5/9$ come from?** Divide the points equally into red, blue and yellow groups. Leave pairs within each group blank. Draw all arrows between groups in the direction red → blue → yellow → red. Three independent color draws give 27 equally likely sequences.

|Which sequences pass?|How many?|
|---|---:|
|One of each color, forming a three-arrow loop|$3\times2\times1=6$|
|Two of one color and one of the color it points to, such as red, red, blue|$3\times3=9$|

That gives $(6+9)/27=5/9$. As the groups grow, the fraction for three **distinct** points approaches the same number. This shows how to approach the target in the first question. We still need to rule out every way of picking faces that might beat it in the limit.

### 3. The generalized FDF conjecture · Allow four-cycles and remove faces

![A directed square goes from A to B to C to D and back to A. All four triples pass the arrow tests. We remove ACD by choice.](generalized-fdf/figures/generalized.svg)

Now allow the square on the left. Look at ACD again. This time it is **C → D → A**, so it passes both tests. All four faces qualify, giving a whole tetrahedron! We choose to remove ACD. On a larger graph we must leave at least one face out of every group of four.

**What do we want to prove?** Allow directed squares and choose any subset of the qualifying faces. If every four points still miss a face, can we prove that the fraction kept is at most $5/9$ **in the limit as the number of points grows**?

**Try the weighted version.** Think of A, B, C and D as four bags of equal size. Draw a bag three times independently. Drawing the same bag twice represents two different points with no arrow between them. Every four draws must still miss a face, even when bags repeat.

There are $4^3=64$ ordered draws. Which ones pass the arrow tests, and how many survive after we remove ACD?

|Draws|Before removal|After removal|
|---|---:|---:|
|Three different letters. Each face has six orders.|$4\times6=24$|$3\times6=18$|
|One letter twice. For each arrow X → Y, XXY, XYX and YXX pass.|$4\times3=12$|$4\times3=12$|
|Three copies of one letter. No arrows touch the points.|0|0|
|**Total**|**36**|**30**|

For example, AAB passes because both A points point to B. ABB fails because A sends two arrows. The picture counts **3 of 4** faces on distinct letters. The bag game counts **30 of 64** ordered draws, including repeated letters.

[Lean checks for the examples](generalized-fdf/GeneralizedFDF/Illustrations.lean) · [Drawings from the same data](generalized-fdf/Render.lean) · [Cases proved so far](generalized-fdf/README.md)

**How do the questions fit together?** Original FDF fixes the rule for keeping faces. Generalized FDF allows directed squares and deletions. Turán allows any choice of faces, with no arrows required. A bound for the arrow games still leaves the choices that arrows cannot describe.

## Research status

| Problem | Result in this repository | Verification |
|---|---|---|
| [All tetrahedron-free 3-graphs](cove/README.md) | Computer-assisted upper bound below 0.557248268844 | Integer replay and Lean 4 proof |
| [Weighted oriented models with face deletions](generalized-fdf/README.md) | $p\le 5/9$ for specified ranges of pair density and for all complete multipartite underlying graphs | Lean proofs of these cases and a fractional cover inequality |

Both the unrestricted generalized FDF question and the ordinary Turán conjecture remain open here. The oriented model imposes extra structure. We have no reduction from arbitrary tetrahedron-free 3-graphs to that model.

## Generalized Fon-der-Flaass models

[Flynn Bettens's preprint](https://doi.org/10.5281/zenodo.24508905) studies orientations without induced directed four-cycles and reports the asymptotic $4/9$ lower bound in the covering convention, equivalent to $5/9$ from above for complements. Our finite weighted model allows these cycles. A symmetric face table may discard candidate triples, and the four face values on any four positions must sum to at most three.

[The Lean project](generalized-fdf/README.md) proves $p\le5/9$ when the probability of adjacency of two independent samples is at most $10/21$ or at least $2/3$. It also proves the bound for every complete multipartite underlying graph. These results allow fractional face values. A [five-type example](generalized-fdf/GeneralizedFDF/Separation.lean) rules out covering every such binary table by a full table on the same types. The binary question with arbitrary underlying graph is [defined](generalized-fdf/GeneralizedFDF/Model.lean) as `GeneralizedFDF.Conjecture`. No priority claim is made.

## Ordinary tetrahedron density

$$
\pi(K_4^{(3)})\le
\frac{219783668420166481}{394408885067163152}
<0.557248268844.
$$

[Seven-position certificate, proof and replay](cove/README.md) · [Lean upper bound](cove/formal/Finish.lean) · [Earlier joint certificate](fusion/README.md)

[The Lean theorem](cove/formal/Finish.lean) proves the ordinary upper bound. It uses one score for the expectation identity and the price bound. Catalogue coverage and full permutation checks use `native_decide` and trust Lean's compiler. [Axioms and logs](cove/theorem.log) · [Joint flips and random gains](flips/Joint.md)

[Degree deviation and randomized reweighting](cove/README.md) · [Lean theorem](cove/formal/Strength.lean)

[Reweighting a cyclic triple of mass at least 55% and sampling layers](braid/README.md) · [Lean theorem](braid/Extension.lean)

[Sharp link bounds for two layers and a reweighting inequality](loom/README.md) · [Lean upper bound](loom/Local.lean) · [Sharpness](loom/Lower.lean)

[Three anchors in all 218 extremal classes through 13 vertices](compensation/README.md) · [Conditional bound in Lean](compensation/Anchors.lean) · [Test without an orientation](compensation/Raw.lean)

[Link colourings on 218 classes](links/mixed/catalogue/README.zh.md) · [Mixed triangles](links/mixed/README.zh.md) · [Seven induced patterns in extremal sequences](links/README.md) · [Matching missing cycles](links/Cycles.zh.md) · [Recovering ordered sign words from pair neighborhoods](rows/README.md)

### Can profitable flips find a global optimum?

[Two tests of greedy updates](flips/README.md) start at the fixed-pair optimum. On nine vertices, taking a largest gain at every step can stop at 52 faces when 54 are possible. On arbitrarily large instances, strictly profitable moves can lead to a suboptimal strict local maximum. [Nine-point Lean checks](flips/Nine.lean) · [Eleven-type Lean checks](flips/Trap.lean)

On 12 points there is a tetrahedron-free example with 118 faces. Removing just one face cannot unlock any new face. Removing two particular faces unlocks four. Another valid choice on the same 12 points has 136 faces. [Example and proof for all sizes](sail/Flips.md) · [Lean checks](sail/formal/Flip.lean)

## Affine bound and fixed-matrix separation from 14 December

Our [affine certificate and proof](affine/README.md) for ordinary tetrahedron density give the computer-assisted candidate bound

$$
\pi(K_4^{(3)}) \le \frac{301237472486587007}{540371501481299682}
\approx 0.5574636553941432.
$$

We retain [Brian Daley's Step 3](https://github.com/brian-egra/turan-tetrahedron-0557467) Gram factors, keep a common unknown density in the variational terms, refit signed weights and add 16 induced-subgraph cuts. A 28-row witness shows a strict improvement over arbitrary five-point stationarity weights on this fixed background. The unfiltered optimum threshold for this row test lies between 0.557463710 and 0.557463716. The conjecture remains open. The result awaits independent review.

Run **OMP_NUM_THREADS=16 ./affine/run.sh** and **lean affine/Affine.lean** for this update. See [instructions and attribution](affine/README.md) and [replay log](affine/replay.log). Lean checks selected algebraic lemmas.

## Earlier experiments on the Jeong et al. model

[Proof outline](PROOF.md) · [中文证明与实验](20261214_TuranDense.md) · [Verification logs](checks/)

| Certificate | What varies | Result |
|---|---|---|
| [Fixed background](candidate.json) with the filters disabled | Keep the supplied five-point weights | 0.5577903649243696 |
| [Obstruction](barrier.json) for that same background | Optimize over **all** real five-point weights with positive row denominators | Every resulting row maximum exceeds 0.557787487 |
| [Fixed background](candidate.json) with three filters | Use the supplied five-point weights and three nonnegative multipliers | 374544508617197 / 671483232694272 ≈ 0.5577868372295277 |
| [Reoptimized background](comparison.json) | Change the matrices, global multiplier and weights. Set all filter multipliers to zero | 2229843611709 / 3997662901304 ≈ 0.5577868036301025 |

The obstruction uses 64 extension rows whose positive integer multiplicities cancel all 90 correction columns at the stated threshold. It bounds the power of a particular family of proofs with fixed data. It gives no lower bound on the density and leaves the comparison with freely optimized matrices open.

<!-- bounds:start -->
## Turán tetrahedron density · International comparison of public upper bounds

2026-12-16 · Smaller is stronger. One entry per team, ordinary density only. Fractions are rounded up to 12 decimals. Coverage is limited to the public sources below.

|Rank|Upper bound|Authors|Proof and scope|
|---:|---:|---|---|
| **1** | **0.557248268844** | **Anxin Tian, Huiwen Yang (HKUST)** | **[Certificate · Lean 4](cove/README.md)** |
| 2 | 0.557466816168 | Brian Daley | [Rational certificate](https://github.com/brian-egra/turan-tetrahedron-0557467) |
| 3 | 0.557522 | Bernard Lidický, Jan Volec | [Table 2, upper bound](https://arxiv.org/pdf/2610.33850#page=4) |
| 4 | 0.557788976679 | Gyeongwon Jeong, Seonghun Park, Seonghyuk Im, Joonkyung Lee, Hongseok Yang | [Theorem 1.1 · Lean 4](https://arxiv.org/pdf/2609.27495v2) |
| 5 | 0.561464687226 | Bitter Lemma | [Exact threshold](https://github.com/bitterlemma/erdos-500) |
| 6 | 0.5615 | Rahil Baber | [Section 5.1](https://arxiv.org/pdf/1201.3587#page=14) |

**Also reported, 0.55733.** [Table 2 and reference 30](https://arxiv.org/pdf/2610.33850#page=4) cite a private communication by Katsuki Fujisawa, Aldo Kiem, Sebastian Pokutta and Christoph Spiegel. We list it separately because we found no public proof. [Ranking checks](comparison/README.md)
<!-- bounds:end -->

## Context as of 14 December 2026

The smaller of the two earlier certificates improves on the [Jeong–Park–Im–Lee–Yang v2 baseline](https://arxiv.org/pdf/2609.27495v2) by about $2.17305\times10^{-6}$. Our verification has a different scope. Their [Lean project](https://github.com/taeyool/tetrahedron-turan) proves the actual Turán-density inequality.

| Source | Reported upper bound (approx.) | Evidence in the source |
|---|---:|---|
| [Jeong et al., v2](https://github.com/taeyool/tetrahedron-turan) | 0.557788976679 | End-to-end Lean proof |
| Earlier experiments here | 0.557786803630 | Integer scans and selected Lean lemmas |
| [Hashimoto](https://github.com/ramuza0113-sketch/tetrahedron-turan-lean4/tree/b9599a38c62e0f333ab3509899ddd27a6058dc8a) | 0.557734819949 | Integer verifier and Lean lemmas |
| [Lidický and Volec, Table 2 and §4.4](https://arxiv.org/pdf/2610.33850#page=4) | 0.557522 | The paper describes interval verification |
| [Daley](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c) | 0.557466816168 | [Rational certificate summary](https://github.com/brian-egra/turan-tetrahedron-0557467/blob/55621b5a6453d3f10259356152d9dcf6bf6cc77c/verifier/step3_exact_cert.json), integer verifiers and Lean lemmas |
| [Affine certificate](affine/README.md) | 0.557463655394 | Integer scans, full permutation cross-checks and partial Lean lemmas |

We replayed Daley's original verifier and our certificates. Other entries follow their sources. Lidický and Volec also list 0.55733 from Fujisawa, Kiem, Pokutta and Spiegel as a [private communication, reference 30](https://arxiv.org/pdf/2610.33850#page=15). This selection of sources establishes no priority claim.

## Reproduce the earlier experiments

Use little-endian Linux with Python 3.12, a C++17 compiler available as both `g++` and `c++`, GNU coreutils and Lean 4.19.0. Allow at least 1 GiB of temporary disk per scan. Keep Python assertions enabled.

```sh
git clone https://github.com/EdwardTex/TuranTetrahedron.git
cd TuranTetrahedron
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=3 THREADS=32 ./check.sh
```

Each scan covers 477,965 labeled six-vertex systems with 964 representatives, then checks 13,051,375 seven-vertex extensions, including isomorphic repetitions. Compare the final fraction and `PASS` with [filters.log](checks/filters.log) and [comparison.log](checks/comparison.log). The first maximum printed omits the corrections. Thread order can change which tied witness is printed.

The two scans took 72.316 s and 71.794 s when run concurrently with 32 threads each on x86-64 Linux, g++ 13.3.0, Python 3.12.3, NumPy 1.26.4 and SciPy 1.12.0. The [Lean log](checks/lean.log) records per-file times. The script runs the checks sequentially.

## What the earlier checks cover

* [verify.py](verify.py) instruments the upstream C++ verifier in a temporary directory. Two implementations compare raw maxima using some common inputs. The first supplies all row numerators for the corrected scans. Cross multiplication compares fractions exactly. [barrier.py](barrier.py) reconstructs the obstruction from the 64 masks.
* [Dense.lean](Dense.lean) handles pullbacks, restriction and auxiliary finite inequalities. [Aggregate.lean](Aggregate.lean) formalizes the summation step. [BarrierNumbers.lean](BarrierNumbers.lean) checks expanded integer identities. The graph-to-coefficient translation, full enumeration, connection to the expanded identities and real extremal argument remain outside Lean.
* The release contains certificate inputs and verification code. Reproducing the numerical search trajectory is outside its scope.

## Attribution

The files under `search/` and `certificate/` are an unmodified subset of [Jeong et al., commit 28b83b6](https://github.com/taeyool/tetrahedron-turan/tree/28b83b6f215cb886d2abdc89b33fdae3f17a7e3f). See the upstream [LICENSE](LICENSE) and [NOTICE](NOTICE). Both JSON certificates derive from the upstream model with reoptimized seven-vertex factors, a new global multiplier and pointed weights. The inherited example mask is a test input. See [CITATION.cff](CITATION.cff) for attribution of this release.
