# Transversal faces in every equal cut

[中文证明](README.zh.md) · [Fixed anchor distributions](Game.zh.md) · [Reproduction log](verification.log)

Let G maximize the number of edges among tetrahedron-free triple systems on n vertices. Choose any three disjoint sets of size $\ell\ge1$. Write r for the number of edges meeting all three sets, e for edges meeting two different sets and the outside, and h for edges contained in a single set. These are unordered counts.

$$
 5r+3e-4h\ge(5-3\sqrt2)\ell^3.
$$

If the sets cover all vertices, every such partition satisfies

$$
 r\ge 2h,\qquad r\ge(5/3-\sqrt2)\ell^3>\ell^3/4.
$$

The argument compares whole-group clones in both directions, then rebuilds the three sets internally while copying one old link outside. Counting extensions of same-set pairs into another set gives an exact finite correction. No classification of extremizers is assumed.

A separate result concerns the order of optimization. For a symmetric tetrahedron-free table with repeated labels allowed, let T be its trilinear form. For every $k=4m+1\ge17$ we construct a table satisfying

$$
 \max_z T(z,z,z)=5/9,\qquad \min_q\max_z T(q,z,z)=5/9+4/(9k).
$$

The second problem requires one distribution of anchors to work for all subsequent reweightings. The example explains why this stronger test can fail off the optimal support. Its underlying density bound also applies to a larger family of tables. The ordinary tetrahedron conjecture remains open here.

Run `bash anchor/verify.sh` with GNU C++17, Python 3, Lean 4.19.0 and the Mathlib environment of the fusion project. [Bounds.lean](Bounds.lean) and [Diagonal.lean](Diagonal.lean) check weighted inequalities and scalar deductions. [Local.lean](Local.lean) checks local configurations. [Fan.lean](Fan.lean) independently evaluates all polar coefficients at 18,953 leaves using `native_decide`, which trusts Lean's compiler. The combinatorial reductions, cone coverage and polarization argument are given in the Chinese reports. C++ checks the finite cut data.
