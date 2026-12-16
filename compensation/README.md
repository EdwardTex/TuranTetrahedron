# Three vertices and link compensation in the tetrahedron problem

[中文证明](README.zh.md) · [Lean bound](Anchors.lean) · [Verification](verification.log) · [Home](../README.md)

All 218 extremal isomorphism classes on 3 through 13 vertices admit the following certificate. Its existence at arbitrarily large orders is **open**. The ordinary Turán density bound remains unchanged.

[Transversal faces in every equal cut](../anchor/README.md) gives a necessary condition for all ordinary face maximizers and studies the limits of a single anchor distribution under reweighting.

## A criterion using three pairs

[Proof in Chinese](Pairs.zh.md) · [Lean](Pair.lean) · [Tests](pivot.py)

For a pair bc write $d_{bc}$ for its weighted codegree and $r_{bc}$ for the probability that two independent vertices outside its common neighbourhood form an edge of both links, counted with the original weights. Set $B_{bc}=d_{bc}^2-r_{bc}$. With vertex degrees $D_i$ measured on ordered pairs, every face abc satisfies

$$
D_a+D_b+D_c+B_{bc}+B_{ca}+B_{ab}\le 3.
$$

Thus on an asymptotically degree-regular sequence one face per graph with pair score sum at least $4/3-o(1)$ would suffice. Existence at unbounded orders for extremizers remains open. For each of the 218 finite classes one can find a face where each external vertex extends two of its pairs and at most two unordered external pairs contribute to the three penalties combined.

## Arbitrary triples and link edits

[Chinese report](Levels.zh.md) · [Witness bound](Witness.lean) · [Edit bound](Edit.lean) · [Tests](levels.py)

For any three anchors, let w and t be the probabilities that a random point extends all three or at least two of the anchor pairs, respectively. The preceding bound holds with right side $3+2wt-w^2$, including when the anchors form a missing triple.

Deleting the equal-index rainbow faces of a layered table gives regular examples approaching $5/9$. The pairs with $B\ge4/9$ form a triangle-free graph of density approaching $1/3$. Reaching link density $5/9-o(1)$ from this graph requires deleting a positive mass of old pairs. The examples fail a [six-position test](Six.lean) for optimality under weight changes. The best average recovery of the deficit by two opposite changes of uniform weights tends to $1/4$ in this family. [Wave.lean](Wave.lean) checks the key quadratic bounds. [Levels.lean](Levels.lean) checks the interval arithmetic. [Integer.lean](Integer.lean) gives contrasting bounds for integral perturbations and windows whose two supports overlap in at most two types. The reduction from the construction, perturbation expansion and limit arguments are written proofs.

## A common finite property

Orient some pairs without loops or opposite arcs. Write $O_x$ for the out-neighbours of x and $N_{xy}$ for the third vertices completing xy to a face.

* Each $O_x$ is independent in the link of x. Its size is either $\lfloor n/3\rfloor$ or $\lceil n/3\rceil$.
* One face T works for all vertices. Each $O_x$ meets T in exactly one vertex $a(x)$. The three fibres have sizes differing by at most one.
* The sets $O_x$ and $N_{x,a(x)}$ are disjoint and together miss at most one vertex other than x.

The last allowance matters. At order seven, representative 3 (zero based) admits no such certificate with every row exact.

## Why a vanishing average error would suffice

Take independent positions in a finite probability space with a symmetric Boolean face table H forbidding a tetrahedron even when types repeat. Let p be the face probability. Select any three anchors and assign one to each vertex. Assume only that every assigned anchor lies in the corresponding $O_x$ and that these sets are independent in their links. Put $q_x=\mu(O_x)$, $Q=\mathbb E q_x$, and $R=\Pr[z\notin O_x, H(x,a(x),z)=0]$. Write $s_i$ for the three class masses. Then

$$
p+3\mathbb E q_x^2+\sum_i s_i^3\le 1+6R,
\qquad p\le5/9+2(1/3-Q)+6R.
$$

Count a face, each vertex pointing to both others, and a monochromatic triple. The first two events are disjoint, and there is at most one such source. If the sum exceeds one, all three vertices have the same anchor. For a face, the tetrahedron constraint forces a missing triple with that anchor. For a source, link independence forces one. At least one direction between the two remaining endpoints is absent, contributing to R. There are six ordered pairs. Averaging and applying the tangent bounds proves the claim.

For simple graphs, set xxy to one precisely when x points to y. This preserves the forbidden configuration and gives $p=6|H|/n^3+3Q/n$. Thus on an unbounded subsequence of exact maximizers, $Q\ge1/3-o(1)$ and $R=o(1)$ suffice. Balance of the fibres and the condition that the three anchors form a face are unnecessary for the bound.

## A test without an orientation

[Raw.lean](Raw.lean) starts with any three anchors and any assignment. Put $r_{xy}=1-H(x,a(x),y)$, $W_x=r_{xy}r_{xz}$ and define the other wedges cyclically. Charge $U_{xy}=r_{xy}$ on monochromatic triples and $U_{xy}=W_xW_y$ otherwise. Then

$$
S=\mathbb E[W_x(1-H(x,y,z))-U_{xy}],\qquad
p+3S+\sum_i s_i^3\le1.
$$

For a non-monochromatic missing triple with k wedges, the net count is $k-\binom{k}{2}\le1$. Within a class, r is symmetric and a face requires at least one missing anchor triple. Hence $S\ge1/9-\epsilon$ suffices for $p\le5/9+3\epsilon$. The [layered tests](test_raw.py) attain equality. In the [eleven-type local optimum](../flips/README.md), the [maximum](trap.log) over assignments constant on each original type is $120/1331<1/9$. The search permits repeated anchors, fixes the first by translation, and orders the other two by exchanging labels. [Counting missed triples](Split.lean) with distinct original types gives $3S+\sum_i s_i^3\le 578/1331<4/9$ even under arbitrary splitting of each type among the three labels, with the face table fixed. [Marginal.lean](Marginal.lean) verifies the product sampling identity. The regrouping by original types is a written argument, and the exhaustive lower bound of ten missed unordered triples uses C++.

## Reproduction and scope

Run from the repository root with Lean 4.19.0, Lake, mathlib v4.19.0, Python 3.10+ and GNU C++17 on Linux.

```sh
bash compensation/verify.sh
bash compensation/trap.sh
```

The first script uses the pinned environment in [fusion/formal](../fusion/formal/lakefile.toml). It builds the finite catalogues in a temporary directory, reproduces [the orientation masks](orientations.txt), checks them independently and replays fifteen Lean modules. The second script tests the eleven-type example.

* [Enumeration](enumerate.cpp) deletes a minimum-degree vertex and extends smaller graphs by all admissible links. The lower cutoff at order s−1 from e faces on s vertices is $e-\lfloor3e/s\rfloor$. Isomorphism is checked by full backtracking inside codegree buckets. Saturation of every target-size representative excludes larger graphs by taking subsets of faces.
* [Search](find.cpp) assigns rows in order of increasing remaining choices. Each saved line gives n, the zero-based representative and one out-neighbour bitmask per vertex. [Independent checks](verify.py) recover the common face, check all repeated four-position words, and exhaust specific negative tests.
* [Budget](Budget.lean) and [Reverse](Reverse.lean) bound the total contribution of missing faces and fourth-vertex witnesses. The [Chinese report](README.zh.md) includes the stronger aggregate test passed by the same 218 certificates and two ten-vertex obstructions to pointwise compensation.
* [Lift](Lift.lean) proves the tag criterion for tetrahedron exclusion and integer slope uniqueness. A [sparse addition to blow-ups](lift.py) yields maximal asymptotically optimal graphs with every link independence number $O(N^{4/5})$. The construction and limiting argument are in the Chinese report.

The finite enumeration, transfer from simple graphs, lift size estimates and asymptotic deductions are outside Lean. The Lean proofs use only standard axioms. For earlier finite results and nonuniqueness see [Frohmader, Sections 1 and 4](https://arxiv.org/pdf/0806.4208). We make no priority claim.
