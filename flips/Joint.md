# Coordinated flips in the eleven-colour example

[中文](#联合翻转) · [Starting graph](README.md) · [Lean](Escape.lean) · [Independent enumeration](joint.py)

Let each colour have $m\ge3$ vertices. Inside colours $0,10,5$ mark $r$ vertices each. In colour $3$ mark $a$. Only pairs in the same marked group are pivots. A triple without a pivot keeps its old status. Three vertices of one marked group give a nonedge. With two vertices in a marked group, take the triple exactly when the third vertex belongs to one of the three indicated colours or to the indicated extra marked group.

|Marked colour|Three colours|Extra marked group|
|---|---|---|
|0|0,2,4|10|
|10|6,8,10|5|
|5|1,3,5|0|
|3|1,3,10|0|

There are fifteen labels, eleven ordinary and four marked. The test `Escape.allLabels` checks symmetry and, for each included triple, that the intersection of its three pair neighbourhoods is empty. The test includes repetitions of labels. Thus no four vertices form a tetrahedron, for any allowed group sizes.

Each pivot of a group of size $b$ loses $3m$ old faces. Its new supply is $3m-b+r$. No triple counted in either supply contains two pivots. The first three groups break even. The gain is therefore

$$\binom a2(r-a).$$

Taking $r=3,a=2$ gives one additional face from ten pivots. This establishes sufficiency. With $r=m$, mark vertices of colour 3 independently with probability $p$. The gain counts triples in colour 3 having exactly two marks. Its expectation is $3p^2(1-p)\binom m3$. The maximum is $\frac49\binom m3$ at $p=2/3$, by
$$\frac49-3p^2(1-p)=(3p+1)(p-2/3)^2.$$

At $m=9$ the mean gain is $112/3$. Fixing $a=6$ gives 45 additional faces. The new graph still falls short of 88,209 faces. This is a way to leave one local optimum. The three groups must be updated together. Checking legality only after individual gains have been added would be invalid.

## 联合翻转

[起始图](README.zh.md)的 11 个颜色各有 $m\ge3$ 个顶点。在颜色 0、10、5 各标记 $r$ 个点，在颜色 3 标记 $a$ 个点。只允许改含同色标记点对的面。同一组的三个标记点不成面。若恰有两个点属于同一标记组，第三点可以来自表格中列出的三个颜色，或最后一列指定的标记组。其他三元组不变。

将标记点单列为四个新标签。Lean 检查这 15 个标签上所有成面的三元组，确认三个点对的邻域交集为空，因此不能再加一个第四点凑齐四面体。允许标签重复，故结论适用于任意合法组大小。Python 独立枚举了全部 3,060 个四标签多重集。

大小为 $b$ 的组中，每个改动点对原来有 $3m$ 个第三点。现在三种颜色共 $3m$ 个点，要去掉本组 $b$ 个点，再增加指定标记组的 $r$ 个点。新旧面均不会被两个改动点对重复计数。前三组收支平衡，最后一组净增 $\binom a2(r-a)$。取 $r=3,a=2$，十个点对联动就能净增一面。

若取 $r=m$，再以概率 $p$ 独立标记颜色 3 的每个点，净增数恰等于该颜色中正好两个点被标记的三元组数。期望收益为 $3p^2(1-p)\binom m3$，上面的恒等式说明这个随机方案以 $p=2/3$ 最好。99 个点时，平均增加 $112/3$ 面，固定标记 6 个点增加 45 面。这样能离开当前局部最优，仍未赶上 88,209 面的另一种构造。

Run `lean Escape.lean` and `python3 joint.py`. The Lean checks cover the label table, the sizes and disjointness of the old and new supports, and two numerical specializations. The counting argument for arbitrary sizes is given above.
