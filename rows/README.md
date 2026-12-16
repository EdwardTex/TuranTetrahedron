# Recovering ordered sign words from pair neighborhoods

[中文报告与证明](README.zh.md) · [Witnesses](cuts.txt) · [Reproduction](verify.sh) · [Log](verification.log)

[Finite equality theorem and proof in Chinese](Exact.zh.md) · For $3k$ vertices with a complete tripartite orientation covering the faces, write $l=k-\min |X|$ over the three classes. If at most $\max(1,\lfloor l/3\rfloor)$ directed two-edge paths between the two largest classes are missing as faces, then $e\le (5k^3-3k^2)/2$, with equality exactly for ordered sign words. The deletion condition can be dropped when $l\le2$ or the two largest classes have no alternating four-cycle. [Move.lean](Move.lean) checks the local transfers and [Exact.lean](Exact.lean) checks polynomial estimates.

Partition a tetrahedron-free 3-graph on $3k$ vertices into three equal classes. For each pair $x,y$ in different classes, take the smaller number of missing neighbors in the two classes, excluding the endpoints. Sum these numbers over unordered cross pairs to obtain $L$.

For $p=6e/(3k)^3$ and $\Delta=(L+3k^2)/k^3$, the following bound holds for **every** such partition.

$$
9p\le 5+4\sqrt{3\Delta}+304\Delta.
$$

If $p\ge5/9-\eta$, the hypergraph is within $O(\Delta^{1/4}+\sqrt\eta)$ normalized edit distance of an [ordered sign word](../trade/README.md). The proof orients each pair toward the class with more missing neighbors. Four-point exclusion controls source triples, alternating cycles and monochromatic faces. Sorting rows by outgoing mass recovers three Ferrers diagrams. Going around the three classes transposes the diagrams an odd number of times, forcing them close to a common symmetric diagram.

Thus $L=o(k^3)$ along one sequence of extremizers with $k\to\infty$ would prove the ordinary conjecture. **Existence of this sequence is open.** Near the target density this condition is equivalent to proximity to the ordered family. For tables allowing repeated labels, a shifted diagonal example shows the square-root dependence on $\eta$ is necessary even when the analogous defect is zero.

In the [catalogue](../compensation/README.md) of 218 extremal classes on 3 through 13 vertices, each admits an almost equal partition with at most one missing neighbor on the better side of each pair. Exactly 184 admit zero missing neighbors throughout.

Run `bash rows/verify.sh` from the repository root. [Charge.lean](Charge.lean) and [Bounds.lean](Bounds.lean) verify local obstructions, weighted sums and scalar inequalities. The full reduction, matrix reconstruction and general example are proved in the [Chinese report](README.zh.md). Catalogue completeness and partition minimization rely on C++ enumeration. Python checks all witnesses independently.
