# Seven induced hypergraphs in the tetrahedron problem

[Reconstructing the 218 representatives, antisymmetric prices and simultaneous cloning (Chinese)](valve/README.zh.md)

[中文证明稿](README.zh.md) · [Single-link bounds](One.zh.md) · [Trades and obstruction](Trades.zh.md) · [Reproduce](verify.sh) · [Log](verification.log)

Take a root and three pairs. The link of the root is the octahedral graph with these pairs as parts. Triples meeting all three parts are absent. On the three parts choose an orientation, allowing nonedges. A whole pair from part $i$ together with one vertex of part $j$ is a face precisely for $i\to j$. These rules specify all 35 triples and give [seven isomorphism classes](seven.txt).

**Result for sequences approaching the unrestricted extremal density.** If a tetrahedron-free sequence has density tending to $\pi(K_4^{(3)})$ and the induced densities of all seven classes tend to zero, then $\pi(K_4^{(3)})=5/9$. After removing at most two vertices, the sequence has vanishing normalized edit distance to [ordered sign words](../rows/README.md). In particular, a strict violation of the conjecture would force a uniformly positive combined density of the seven classes in every sufficiently large graph sufficiently close to the unrestricted optimum.

**Open step.** We do not know how to rule out this positive density. The proof needs optimality in the unrestricted problem when changing a vertex link. It gives no standalone $5/9$ bound for the induced avoidance problem.

The [proof draft](README.zh.md) uses an exchangeable limit, pairs sampled in small cells, and a weighted inequality for oriented pairs. A triangle remaining in a link after removing incoming neighbors produces one of the seven patterns by duplicating its vertices. Equality forces the unoriented pairs to behave as an equivalence relation. Hereditary property testing and the earlier ordering argument give stability.

In the [catalogue](roots.txt) of 218 extremal classes through 13 vertices, eight classes contain the patterns. In each, one equal-size pair-neighborhood replacement removes every occurrence and increases the sum of squared codegrees. The [11-type local optimum](../flips/README.md) shows that single-pair optimality alone cannot imply this reduction.

Run `bash links/verify.sh`. Lean checks the 27 labeled orientations, local pricing, finite weighted bounds and parts of a separate single-link criterion. The exchangeable-limit argument, measurable selections, extraction, editing and application of hereditary testing are mathematical arguments in the report. The proof is not formalized end to end. No priority claim is made.

## Joint cycle insertions

[Chinese proof and checks](Cycles.zh.md). In every finite maximum-size example, orient any subset of pairs without digons or a source on a present triple. Each missing directed triangle can be matched to a distinct present triple with exactly one arc, in a common four-set blocked by that triple. This holds even when one such face per blocker is prescribed in advance. A [seven-vertex example](joint.py) passes every single-pair optimization test but admits a joint gain of one, inserting three cycles at a cost of two faces.

A separate conditional argument allows the seven-vertex cycle pattern while replacing three of the other seven-vertex exclusions by stronger six-vertex exclusions. It requires convergence to the unrestricted optimum. Lean checks the abstract matching theorem, local cases, finite weighted packing and the seven-vertex example. The limit and equality arguments remain on paper.

## One common exceptional vertex

In all 218 extremal classes through order 13, there is a partial orientation without digons in which every outdegree is a floor or ceiling of $n/3$ and every out-neighborhood is independent in its link. Remove the incoming neighbors from each link. All resulting graphs can be made bipartite by skipping at most one common vertex as a leaf. That vertex is still tested as a root. [Certificates and verification](mixed/catalogue/README.zh.md).

The [weighted estimate](mixed/README.zh.md) permits even a different exceptional set for each link, with total size $o(n^2)$, and requires only that the remaining mixed triangles be directed cycles. With minimum outdegree at least $n/4$ and average outdegree at least $n/3-o(n)$ this would give the desired asymptotic upper bound. Existence on an unbounded sequence of actual extremizers is open.
