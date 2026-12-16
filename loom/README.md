# Link inequalities for a two-layer cyclic template

Anxin Tian and Huiwen Yang · HKUST · 16 December 2026

[中文](README.zh.md) · [General upper bound](../cove/README.md) · [Home](../README.md#four-points-three-questions)

The statements below concern two prescribed cyclic layers. The existence of a large enough region of this kind in every sequence approaching the ordinary Turán density remains unproved.

## Model

[Board.lean](Board.lean) uses old types 0 through 5, with layer one first and colour given by the residue modulo 3. The arrow on a pair of distinct colours follows the cyclic order if either type lies in layer one and the reverse order otherwise. Faces are non-monochromatic triples in which no point sends two arrows. Types may repeat. The file checks tetrahedron-freeness and exactly 15 faces per 27 colour assignments for each triple of layers.

Each new type i has a symmetric old link $L_i$ with loops allowed. No old face can be a triangle of this link. Each pair of new types has a set of old neighbours independent in both links' intersection. The old pairs use lexicographic order starting at 00, 01, 02, 03, 04, 05, 11, from the low bit. Neighbourhood bit k denotes type k.

Sample independently with replacement within each side. The mass within a layer is uniform across its colours. The normalized masses of the two layers are $(1+t)/2$ and $(1-t)/2$ in either order, with $t$ nonnegative. Direction 1 makes layer two heavier, direction 2 makes layer one heavier. Let $a=5/9$, let $D=9(a-\ell)$ where $\ell$ is the face probability for one new and two old samples, and let $G=9(r-a)$ where $r$ is the face probability for two new and one old.

## Checked bounds

Write $C=(18-2\sqrt6)/5$.

- [Bridge.lean](Bridge.lean) proves $G\le CD$ for one layer and $G\le2CD$ for two layers of equal mass. The latter coefficient is sharp. [Sharp.lean](Sharp.lean) checks six links, a positive distribution, positive deficit and equality. It divides both D and G by 9.
- [Local.lean](Local.lean) proves that for $0\le6t\le1$ there is a $q\ge0$ with

$$
(1-t)^2 q\le4D,\qquad 16(1-6t)(G-8q)^3\le27D^2.
$$

  If $16t\le(1-t)^2$, then $tG\le2D$. For positive t in this range the optimal linear coefficient is $2/t$. For each $Kt<2$, [Lower.lean](Lower.lean) gives four new types with $G>KD$ for either direction.
- [Family.lean](Family.lean) gives six links with $D=t^3/2$ and $G=t^2(3+ct)/4$. Here c is 0 for a heavier first layer and −1 for a heavier second layer.

## Reweighting

[Clip.lean](Clip.lean) works in units without the factor 9. Write A for the absolute difference between layer masses, B for twice the smaller mass and Z for the new mass. A uses the heavier layer alone, B both layers equally. For these two distributions denote the deficits by D and R, and the gains by G and K. E is the mixed deficit. H represents the internal excess on the new side. Put

$$
F(A,B)=H+3Z^2(AG+BK)-3Z(A^2D+2ABE+B^2R).
$$

For nonnegative masses and deficits and $G\le CD$, $K\le2CR$, the theorem `clip` proves

$$
x=\min(A,CZ/2),\quad y=\min(B,CZ),\quad
F(x,y)\ge F(A,B)+3Z((A-x)^2D+(B-y)^2R+2(AB-xy)E).
$$

The theorem `contract` takes a bound on the smaller region as an explicit hypothesis. The theorem `barrier` gives $A+B<3CZ/2$ when both directional excesses are positive. These are scalar implications with the stated input conditions.

## Replay

[Types](Types.lean), [Common](Common.lean), [Full](Full.lean) and 128 batches check the catalogue and the pairs covered by the counting bound. [Gram](Gram.lean) checks the other 777 link labels using exact inner products in the quadratic field. [Pay](Pay.lean) averages the inequalities. [Pivot](Pivot.lean), [Ridge](Ridge.lean) and [Joint](Joint.lean) treat the nine zero-deficit links at equal mass and the error due to the remaining ones.

Lean 4.19.0 and a pinned Mathlib are used. The finite checks rely on the Lean compiler via `native_decide`. The [log](check.log) includes axiom audits. The environment variable `LOOM_JOBS` controls parallelism and defaults to 8.

```bash
sha256sum --quiet -c SHA256SUMS
bash check.sh --cache
```
