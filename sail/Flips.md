# Dynamic face updates · 动态翻转

[中文](#动态翻转的局部最优障碍) · [Lean proofs](formal/Flip.lean) · [Audit](formal.log)

## One fixed pair

Fix distinct vertices A and B. Write $r=n-2$ and let $d$ count selected triples ABX. Count **distinct** selected triples meeting A or B. For an unordered pair C,D outside A,B, we may have both ACD and BCD unless both ABC and ABD are present. In the latter case we can have at most one. The total is therefore at most

$$d+2\binom r2-\binom d2\le 2\binom r2+1.$$

This is sharp for $n\ge3$. Keep one ABX and all ACD and BCD, with no triples entirely outside the pair. Every four-set containing both A and B misses at least one ABX, and every other four-set misses a triple entirely outside the pair. Taking two ABX instead also works if we drop one face on the unique conflicting four-set. Setting every ABX to absent loses one face compared with the optimum. These counts say nothing about simultaneously maximizing the counts at all pairs.

## Why a positive-gain rule can get stuck

Let $m\ge2$. Split $6m$ vertices into classes A, B and C of sizes $3m,m,2m$. Keep precisely ABC, AAB, BBC and CCA triples. Repeated letters mean distinct vertices of one colour. Compare this with equal sizes $2m,2m,2m$ under the same rule.

|Sizes|Faces|Limiting density|
|---|---:|---:|
|$3m,m,2m$|$(35m^3-11m^2)/2$|$35/72$|
|$2m,2m,2m$|$(40m^3-12m^2)/2$|$5/9$|

**The minimum number of old faces that must disappear in an improving batch is exactly $m$.** The number of simultaneous additions is unrestricted.

Every missing triple has at least $m$ distinct witnesses. For AAA use any B. For AAC also use any B. Rotate the three colours for all other cases. Each witness together with the missing triple already has its other three faces. Adding that triple forces a deletion for each witness. These deletions are distinct since each contains its own witness and two vertices of the fixed triple.

For the matching move choose two A vertices u and v. Remove all $uvb$ with b in B. Add all $uva$ with a a different A vertex. This removes $m$ faces and adds $3m-2$, a gain of $2m-2$. A new tetrahedron would need one of these new faces. A fourth vertex in A leaves another AAA absent, in B leaves the removed face absent, and in C leaves an AAC absent. Thus the move is legal.

For $m=2$ the smaller construction has 118 faces and the balanced construction has 136. A rule allowing only one old face to be removed cannot add even a single missing face. Removing two particular faces permits four additions.

## 动态翻转的局部最优障碍

固定一对点 A、B，令 $r=n-2$，有 $d$ 个形如 ABX 的面已选。对于其余点中的每一对 C、D，若 ABC 和 ABD 都选了，则 ACD、BCD 至多选一个，否则至多选两个。因此，含 A 或 B 的**不同**面数至多为

$$d+2\binom r2-\binom d2\le 2\binom r2+1.$$

保留一个 ABX 以及全部 ACD、BCD，不选任何完全位于外部的面，即可取等。若保留两个 ABX，只需在唯一冲突的四点组删去一个只含 A 的面，也可取等。若所有 ABX 都不选，每个 ABCD 已经缺失 ABC、ABD 两面，只能贡献 ACD 和 BCD。分别优化各个点对时，同一个面的取舍可能冲突。

**精确的翻转门槛。** 取 $m\ge2$，把 $6m$ 个点分成大小为 $3m,m,2m$ 的 A、B、C 三组。选且只选 ABC、AAB、BBC、CCA 四种面。相同字母表示同组内的不同点。图中没有四面体。

* 缺面 AAA 配任意一个 B 点，另三个面都是 AAB。缺面 AAC 配任意一个 B 点，另三个面是一个 AAB 和两个 ABC。循环换色就列完了所有缺面。故每个缺面至少有 $m$ 个见证点。想把它加入，必须为每个见证点删掉一个旧面。每个被删面都含自己的见证点和原三点中的两点，不能重复使用。因此即使允许一次增加任意多个面，删掉少于 $m$ 个旧面时也加不进任何新面。
* 固定两个 A 点 u、v，删去所有 $uvb$，其中 b 在 B。加入所有 $uva$，其中 a 是另外一个 A 点。删 $m$ 个、加 $3m-2$ 个，净增 $2m-2$ 个。若新面与第四点形成四面体，该点在 A 时另有 AAA 缺面，在 B 时缺刚删掉的面，在 C 时缺 AAC。三种情况都不可能。

第一种图有 $(35m^3-11m^2)/2$ 个面，极限密度为 $35/72$。同样的规则换成等大的三组有 $(40m^3-12m^2)/2$ 个面，极限密度为 $5/9$。例如 $m=2$ 时，12 个点的这两种图分别有 118 和 136 个面。前者单删一个面无法加面，成批删两个就能加入四个。这个例子排除了以固定删面预算下的局部最优直接证明全局最优的推理。它不是 Turán 猜想的反例。

## Scope of the Lean checks · Lean 核验范围

[Flip.lean](formal/Flip.lean) proves the pairwise inequality, the scalar count bound given its summed premise, the colour-table checks, the witness injection for any finite deletion set, the before/after patterns, the gain arithmetic and the polynomial comparison. The passage from the tables to the counts uses the elementary counting argument above.

Lean 核验了四点局部限制、已求和前提下的标量界、颜色表禁令、任意有限删面集上的见证单射、变更模式、收益代数与计数多项式比较。从颜色表到面数的组合计数见上文。
