# An affine seven-vertex certificate for the tetrahedron

Anxin Tian and Huiwen Yang · HKUST · 14 December 2026

[中文完整证明](README.zh.md) · [Certificate](proof.json) · [Control](control.json) · [Replay](replay.log)

We obtain a computer-assisted candidate upper bound for ordinary edge density

$$
\pi(K_4^{(3)})\le\frac{301237472486587007}{540371501481299682}
\approx 0.5574636553941432 .
$$

The conjectured value is $5/9$. Independent review is invited.

## Attribution

All Gram factors, the model catalog generator, the second-order cones and the base evaluators come from [Brian Daley's Step 3](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c). Daley [tested four-root induced-subgraph cuts](https://github.com/brian-egra/turan-tetrahedron-0557467/blob/55621b5a6453d3f10259356152d9dcf6bf6cc77c/paper/paper.tex#L693-L706) and omitted them in the final tetrahedron certificate. His [work on the tetrahedron minus an edge](https://github.com/brian-egra/turan-k4-minus-0285719/blob/1a5ab47b2cbe391b8cb492433120473cce13cfd9/paper/main.tex#L248-L293) uses a self-consistent ratio for cuts. See also [Liu on second-order perturbations](https://github.com/Ferry1231/turan_4_2_perturbation/tree/0e42328b68f18d8bb9ef8b92d4755a7e1d82e8d3).

Here we keep the same variable density in the second-order and signed degree terms of the full tetrahedron model, refit 63 coefficients, supply 16 cuts, and certify a separation with 28 rows.

## Proof

For a finite tetrahedron-free triple system, maximize the ordered edge probability over vertex distributions. Write $q$ for the maximum. Uniform weights and passage to the limit suffice to deduce the Turán bound. Draw seven independent positions with replacement at a maximizer. Repeated vertices create no edges on triples containing both copies, so the pullback is tetrahedron-free.

Every positive-weight vertex has ordered degree $q$ by first variation. For a function $f$ of five sampled positions with distinguished root $i$ and two fresh positions $u,v$, the expectation of $f(e_{iuv}-q)$ vanishes. Conditional on four roots, for any weight function $g$ on their extension flags, the expectation of $(q-e_{XYZ})g(X)g(Y)$ is nonnegative. Indeed, reweight each vertex by $1\pm t g$ for small positive $t$, clear the cube of the normalizer and add the two inequalities. The constants vanish, leaving the quadratic terms. For a nonnegative selector $f$, reweighting directly by $f$ gives a nonnegative expectation for $(q-e_{XYZ})f(X)f(Y)f(Z)$, including zero selected mass.

Evaluate Daley's Step 3 on row $G$ with **both** density parameters set to the variable $q$. Shift the lower-minus-upper five-point multipliers by the vector z divided by $S=20\,000\,000^2$. The two inputs to the evaluator are evaluations of an affine function, with no prior bound assumed. Ordinary Gram terms have nonnegative expectation by conditional independence. The preceding variational arguments handle the other terms. Add the cuts

$$\sum_j w_j(qB_j-A_j)/(35S)$$

where $B_j$ counts four-subsets selecting all three remaining vertices and $A_j$ counts those with an edge on the complement. A filter lists the number of root edges, accepted extension indices and weight numerator. Extension indices rank legal six-bit masks in ascending order starting at zero, with lexicographic root pairs and canonical root mask $2^t-1$ for $t$ edges. The checker verifies invariance under all canonical root labelings.

The resulting coefficient $C_G(q)$ satisfies $\mathbb E C_G(q)\ge q$. Let $D=10^9, L=557463656, J=D$. The integer slacks $l,h$ of $q-C_G(q)$ at $L/D,J/D$ have common denominator $2520SD$. All rows satisfy $h>l>0$. Their largest zero $(Lh-Jl)/(D(h-l))$ is the displayed bound, attained by row 764106. Above it every slack is positive, contradicting the expectation inequality.

## Separating the cuts

Hold the Gram matrices and normalization fixed. Without cuts, allow arbitrary signed degree tests on rooted five-point types. At $t=0.557463710$, the positive integer masses in proof.json cancel each column counting hits minus $t$ times occurrences over the 105 choices of a five-set and root. The weighted excess of the unfiltered coefficient over $t$ is strictly positive. Hence no choice of weights can make every coefficient at most $t$. This also allows refitting DS4 terms. Split $F(0;123)(e_{456}-e_{045})$ at $t$ and average over all labelings. The first centered test uses root 4 and observations 01234, the second root 0 and observations 01236. Both belong to the same span. Taking $F$ to indicate an edge through 0 also covers global degree stationarity.

The control attains positive slack throughout $[0.557463716,1]$ by the two endpoint checks. Thus the infimum threshold for this fixed-background row test without selections lies in $[0.557463710,0.557463716]$. This is a limitation on certificates. It does not lower-bound the Turán density or cover changing the Gram matrices.

## Reproduction

From the repository root run **OMP_NUM_THREADS=16 ./affine/run.sh**. It clones the pinned MIT-licensed upstream in a temporary directory. Set DALEY_REPO to a local Git clone for offline use. Use little-endian Linux, Git, GNU sed, make, g++ with OpenMP and C++20, Python and NumPy. Allow 4 GiB free disk. The script enlarges the second evaluator's test set to every model. Both base scans compare integers before cuts, and weighted cut counts are computed twice. The 104-thread run took 86 s including setup. A preliminary search value of 0.557463335 failed verification because the search script used an incorrect interpolation origin. It is discarded.

Run **lean affine/Affine.lean** with Lean 4.19.0 for integer interpolation, root comparison and recentering lemmas. The enumeration and mathematical reduction are outside Lean. The release includes verification inputs, excluding the floating-point search trajectory.
