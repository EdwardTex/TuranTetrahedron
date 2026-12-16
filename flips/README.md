# Greedy updates after optimizing a fixed pair

Anxin Tian and Huiwen Yang, HKUST · 16 December 2026

[中文逐步证明](README.zh.md) · [The fixed-pair maximum](../sail/Flips.md) · [Nine vertices](Nine.lean) · [Eleven types](Trap.lean)

A move chooses a pair x,y and may replace **all** faces containing that pair. Every other face stays fixed. The new graph must remain tetrahedron-free and the total number of faces must increase. Two different conclusions are worth distinguishing.

* On nine vertices even a largest-gain move at every step can finish with 52 faces, while 54 are possible. Ties are allowed.
* On arbitrarily large instances a sequence of strictly profitable moves from the same optimal starting pair can end at a strict local maximum of limiting density $63/121$ or reach a construction of limiting density $5/9$. This second result allows any positive gain.

Neither assertion concerns moves that can change arbitrary additional rows in the same step. Both address a limitation of a proof strategy. They leave the Turán conjecture open.

[Coordinated flips](Joint.md) can escape this particular strict local optimum. Ten pivots give one extra face. With 99 vertices a larger random update gives a mean gain of $112/3$ faces, and a fixed choice gives 45. [Lean label tests](Escape.lean) · [Enumeration](joint.py)

[Triangle-free pivot sets and reweighting](width/Triangle.zh.md) (in Chinese) show that no matching of any size can gain a face for $m\ge60$ vertices per type. With triangle-free pivots, a gain requires maximum degree greater than $m/60$. A complete bipartite set of pivots permits a gain of $m^3$ faces.

[Equal-size moves](../trade/README.md) connect extremal catalogues through order 13. On 15 vertices we find two closed components at 275 faces. A [simultaneous perturbation of three rows and their weights](../trade/Split.zh.md) also escapes the eleven-type example.

## The exact update price

On the remaining vertices connect u and v if both xuv and yuv are faces. The new set of third vertices for xy must be independent in this conflict graph. This also suffices because any new tetrahedron must contain xy. Thus the best gain is the independence number minus the current row size.

Start with ABC and every Axy and Bxy for x,y outside the pair. This maximizes the number of distinct faces incident with A or B. On vertices 0 through 8 use A,B,C equal to 0,1,2.

|Faces before|Pair|New third vertices|Best possible gain over all pairs|
|---:|---|---|---:|
|43|26|3,4,5,7,8|3|
|46|28|3,4,5,6,7|2|
|48|57|3,4,6,8|2|
|50|34|6,7,8|1|
|51|01|2,6|1|
|52|Stop| |0|

For each of the 36 pairs at each stage [Nine.lean](Nine.lean) checks a cover of the conflict graph by at most the current row size plus the displayed gain many cliques. Each clique contributes at most one vertex to any independent set. The file checks the initial state, legality, counts and changed rows. [check.py](check.py) independently enumerates all subsets. The balanced cyclic construction gives 54 faces.

## Why large n does not remove the obstruction

Use eleven equal groups of size m, indexed modulo 11. Include every translate and permutation of 001, 003, 005, 012, 017, 018, 019, 025, 026, 027, 036 and 037. Equal digits denote distinct vertices of the same type. The number of faces is $99m^3+33m\binom m2$. The density tends to $63/121$.

[Trap.lean](Trap.lean) checks the type table is symmetric and cyclic, and that a triple is absent exactly when there is a fourth type completing the other three faces. To check the strict local maximum, normalize the pair types to $0,j$ with $0\le j\le 5$. For each of the 2,048 type supports S, reject any conflict between different types. Let B be the loopless types in S and $e(B)$ count the two endpoints in these types, with multiplicity. The maximum number of third vertices on S is at most $m|B|+|S\setminus B|-e(B)$. The previous support T has no loops and its size in actual vertices is $m|T|-e(T)$. The kernel checks every other admissible support has slope at most $|T|$ and a strictly smaller value at $m=3$. This proves strict loss for all $m\ge3$. With the same support all available vertices were already selected.

To reach the table, take A and B of the same type and choose C so that ABC is a target face. Starting from the fixed-pair maximum, process each outside pair xy for which Axy is absent in the target. Delete Axy and Bxy and add all as yet unselected target faces xyz with z outside A,B. A witness type for Axy supplies at least $m-4$ vertices z for which xyz, Axz and Ayz belong to the target. Neither xz nor yz will be processed, so all these xyz are new. For $m\ge7$ each move gains at least one face.

Outside faces stay inside the target. Every added face contains a processed pair and so cannot form a tetrahedron with A or B. At most one ABz is present until the end. Every outside target face has a pair that must be processed, or it would form a tetrahedron with A in the target. Finish by filling the AB row to its target. The same argument reaches the balanced three-group construction on the same vertices for multiples of 33 starting at 99. The [Chinese proof](README.zh.md) includes the replay counts.

## Reproduction and scope

Use Lean 4.19.0 and Python 3.10+ from this directory.

```bash
lean Nine.lean
lean Trap.lean
python3 check.py
```

[Lean nine-point audit](nine.log) · [Lean support audit](trap.log) · [Independent replay](run.log)

The finite checks and scalar comparisons run in Lean. The interpretation of the support counts and the path proof for general m are the arguments above. The Python replay checks every insertion for 99, 132 and 165 vertices.

## Allowing every compatible orientation

[Two integer certificates](prices/README.zh.md) show that for the eleven-type example with $m\ge3$ vertices per type, deleting $r$ faces allows at most $(1-1/(3m))r$ missing directed triangles to be inserted. This is sharp. The orientation may distinguish individual vertices of one type. It must have no digons and no source on an original face. The deletions are unrestricted. A second bound gives a quadratic loss for edits of positive limiting density.
