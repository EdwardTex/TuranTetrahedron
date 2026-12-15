# Seven- and eight-vertex certificates for Turán's tetrahedron problem

**Anxin Tian and Huiwen Yang**<br>
The Hong Kong University of Science and Technology (HKUST)<br>
15 December 2026

[中文说明](README.zh.md) · [Proof outline](PROOF.md) · [中文证明与实验](20261214_TuranDense.md) · [Verification logs](checks/)

## Computer-assisted bound of 15 December

$$
\pi(K_4^{(3)})\le
\frac{6053530130996449121662107919173531119}{10859130661642128402938056554572409752}
<0.557459921942.
$$

[Proof outline, reproduction and verification scope](fusion/README.md) · [Chinese proof](fusion/20261215_Fusion.md) · [Lean analytic transfer](fusion/formal/Transfer.lean)

The two endpoint scans and the eight-position joins passed the integer replay. The Lean density theorem requires a certificate for each tetrahedron-free input, including the sampling identity and row bounds. End-to-end formalization is incomplete. [Lidický and Volec, Table 2 and reference 30](https://arxiv.org/pdf/2610.33850#page=4) list a lower figure of 0.55733 as a private communication. We make no record claim.

## Affine bound and fixed-matrix separation from 14 December

Our [affine certificate and proof](affine/README.md) for ordinary tetrahedron density give the computer-assisted candidate bound

$$
\pi(K_4^{(3)}) \le \frac{301237472486587007}{540371501481299682}
\approx 0.5574636553941432.
$$

We retain [Brian Daley's Step 3](https://github.com/brian-egra/turan-tetrahedron-0557467) Gram factors, keep a common unknown density in the variational terms, refit signed weights and add 16 induced-subgraph cuts. A 28-row witness shows a strict improvement over arbitrary five-point stationarity weights on this fixed background. The unfiltered optimum threshold for this row test lies between 0.557463710 and 0.557463716. The conjecture remains open. The result awaits independent review.

Run **OMP_NUM_THREADS=16 ./affine/run.sh** and **lean affine/Affine.lean** for this update. See [instructions and attribution](affine/README.md) and [replay log](affine/replay.log). Lean checks selected algebraic lemmas.

## Earlier experiments on the Jeong et al. model

| Certificate | What varies | Result |
|---|---|---|
| [Fixed background](candidate.json) with the filters disabled | Keep the supplied five-point weights | 0.5577903649243696 |
| [Obstruction](barrier.json) for that same background | Optimize over **all** real five-point weights with positive row denominators | Every resulting row maximum exceeds 0.557787487 |
| [Fixed background](candidate.json) with three filters | Use the supplied five-point weights and three nonnegative multipliers | 374544508617197 / 671483232694272 ≈ 0.5577868372295277 |
| [Reoptimized background](comparison.json) | Change the matrices, global multiplier and weights. Set all filter multipliers to zero | 2229843611709 / 3997662901304 ≈ 0.5577868036301025 |

The obstruction uses 64 extension rows whose positive integer multiplicities cancel all 90 correction columns at the stated threshold. It bounds the power of a particular family of proofs with fixed data. It gives no lower bound on the density and leaves the comparison with freely optimized matrices open.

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
