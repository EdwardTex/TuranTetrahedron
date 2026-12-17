# 联合翻转与缺面补偿

[返回研究导读](README.md)

**从哪条共性入手？** 有限面数最优图的每张实面，至少被它的两个点对强制保留。这个结论不需要分色。若想进一步控制密度，可读第 4 节的高分面判据和第 5 节的链接覆盖判据。两条路线都还缺一般存在性证明。

本文只讨论无四面体简单三图及相应的加权模型。有限最优指同阶面数最大。用 $P$ 表示普通问题的真实 Turán 密度，渐近最优指密度趋于 $P$。加权密度按三个位置独立抽样计，普通简单图均匀赋权时为 $6|H|/n^3$。有限面密度 $|H|/\binom n3$ 可以超过 $5/9$。

## 1　哪些局部信息值得维护？

* **一对。** 记 $N_{xy}$ 为与 $xy$ 成面的第三点集。在其余点上，若 $xuv,yuv$ 都是面，就连冲突边 $uv$。重选整行 $N_{xy}$ 合法当且仅当新行独立。全局最优时每行都达到独立数。[定义与九点贪心路径](../flips/README.zh.md) · [Nine.lean](../flips/Nine.lean) · [check.py](../flips/check.py)
* **两对。** 记 $K_{xy}$ 为所有最大独立集的交。每张实面 $xyz$ 至少满足 $z\in K_{xy},y\in K_{xz},x\in K_{yz}$ 中两项。否则同时做两次都删除该面的等面数替换。两次共同删面只算一次，合计净增一面。含两个枢轴的四点集缺这张面，故无新四面体。[逐面证明与反例](../links/socket/README.zh.md) · [Core.lean](../links/socket/Core.lean) · [core.py](../links/socket/core.py)
* **动态更新。** 改一张 $abc$ 时，三个共度各改一。冲突图中只有 $F_{at}$ 的边 $bc$ 及其轮换可能改变，其中 $t$ 在三点外，且 $tbc$ 成面。可据此标记待重算的行。批量操作应按最终面集核对，尤其要检查含多个新增面的四点集。这个更新规则没有给出快速维护最大独立集的复杂度保证。

## 2　多对共用删面，如何避免重复计价？

任选标记集 $U$，每个入选点对 $e\subset U$ 的整行只能改选到 $U$ 外。令 $g_e$ 为外部冲突图的独立数减旧外部行长，$C(E)$ 为 $U$ 内含至少一条入选对的旧面数。固定入选集 $E$，最大净增恰为

$$
\sum_{e\in E}g_e-C(E).
$$

合法性来自两个事实。只含两个标记点时，冲突图的独立性排除了四面体。含至少三个标记点且触及入选对时，一张全标记面必缺。因而有限最优图对每个 $U$ 都有整数分配。每对分到 $g_e$ 张含它的内部面，每面至多分一次。已知独立数后可用最大流找违例。九点贪心停在 52 面，三对联动外部增 $1+1+2$ 面，内部只删 3 面，达到 53 面。该阶最优为 54 面。[流、删点加强和移重](../flips/flow/README.zh.md) · [NineFlow.lean](../flips/flow/NineFlow.lean) · [Surplus.lean](../flips/flow/Surplus.lean) · [小图扫描](../flips/flow/small.cpp)

另一种操作先给点对定向，允许缺弧，要求每个出邻域在自身链接中独立。给每个缺失有向三环的每个阻挡点指定一张相关单弧实面。有限最优时，这些环能分别匹配到互异的指定面。实际补环要破坏**所有**阻挡。七点例中单对均不能增面，三个环联合却可添三删二。[匹配定理](../links/Cycles.zh.md) · [Matching.lean](../links/Matching.lean) · [Joint.lean](../links/Joint.lean) · [joint.py](../links/joint.py)

### 十一类型反例给出的操作边界

[原表](../flips/README.zh.md)每类放 $m\ge3$ 个点，任意单对严格局部最优，极限密度 $63/121<5/9$。[Trap.lean](../flips/Trap.lean) 核验类型表与单对选择。下列结论均针对这一族。

|允许的操作|结论与复查|
|---|---|
|任意多对，第三点限于同一标记区外|始终不能增面。[抽样归约](../flips/flow/Trap.zh.md) · [Sweep.lean](../flips/flow/Sweep.lean) · [独立流检验](../flips/flow/audit.cpp)|
|任取相容定向，只补有向三环|删 $r$ 面、补 $a$ 环必有 $3ma\le(3m-1)r$。换定向也不能逃出。[阻挡价格](../flips/prices/README.zh.md) · [Certificate.lean](../flips/prices/Certificate.lean) · [Counting.lean](../flips/prices/Counting.lean) · [check.py](../flips/prices/check.py)|
|允许标记组互供第三点|三组收支平衡，第四组净增。十对可增一面，也可随机标记。[构造与期望](../flips/Joint.md) · [Escape.lean](../flips/Escape.lean) · [joint.py](../flips/joint.py)|
|任意重选含所选点对的面|$m\ge171$ 时严格增面所需最少点对数恰为 10。171 仅为充分门槛。[下界](../flips/width/README.zh.md) · [Local.lean](../flips/width/Local.lean) · [整数预算](../flips/width/verify.py)|
|所选点对组成无三角形图，最大度为 $\Delta$|$60\Delta\le m$ 时不能增面。完全二部割可在 $\Delta=6m$ 时增 $m^3$ 面。[证明](../flips/width/Triangle.zh.md) · [Charge.lean](../flips/width/Charge.lean) · [Cut.lean](../flips/width/Cut.lean) · [triangle.py](../flips/width/triangle.py)|

## 3　面数持平时，能否继续移动？

以共度平方和 $M=\sum_{x<y}d_{xy}^2$ 为次级目标。3 至 13 点的 218 个极值同构类均可每步至多改三对，保持面数且 $M$ 不降，抵达同阶经典图。12 点仅允许互不相交的点对就会断开。15 点的八张 275 面图在宽度至多三、面数不减的操作下分成两个封闭分量。该计算没有证明 275 是极值。任意行数的有序变号族有首段翻转路径，宽度可随规模增长。[路径与封闭性](../trade/README.zh.md) · [Word.lean](../trade/Word.lean) · [paths.py](../trade/paths.py) · [distance.cpp](../trade/distance.cpp) · [closure.cpp](../trade/closure.cpp)

还可以先改写再移重。十一类型表原来等度且切向二次型严格负定。三组等密度改写后存在增密方向，只搜坐标为 $0,\pm1$ 的零和方向会漏掉它。[三组移重](../trade/Split.zh.md) · [Curve.lean](../trade/Curve.lean) · [Eleven.lean](../trade/Eleven.lean) · [eleven.py](../trade/eleven.py)

对达到 $P$ 的点模型，[批量换行再加点](../flips/width/Batch.zh.md)给出带相容条件的二次成本，[随机标记的三次项](../flips/width/Cubic.zh.md)专门检查逐行等质量时的相互影响。尚未从超界推出有利的替代行。[Batch.lean](../flips/width/Batch.lean) · [Algebra.lean](../flips/width/Algebra.lean)

## 4　能否靠一张面或一次分组证明上界？

**一张高分面。** 对 $bc$ 定义 $B_{bc}$ 为共邻域质量的平方，减去两次独立抽样均落在共邻域外且在冲突图中相邻的概率。任意实面 $abc$ 的三点归一度与三对分数之和至多 3。只要在无界阶的面数最优图子列上各找到一张总分至少 $4/3-o(1)$ 的面，点度渐近一致就给出 $P\le5/9$。218 个代表各有一张面，使每个外点恰延伸两对、五点例外至多两个。还未推广到无界阶。[计数与细分障碍](../compensation/Pairs.zh.md) · [Pair.lean](../compensation/Pair.lean) · [pivot.py](../compensation/pivot.py)

* [三个锚点](../compensation/README.zh.md)还能通过指定共邻域恢复出邻域，目录中每行至多差一处。七点已不能统一要求零误差。若在无界阶最优子列上能选到相容定向，每点从三个锚点中指定一个出邻点，平均出度至少 $n/3-o(n)$ 且平均恢复误差 $o(n)$，就足以推出上界。[Anchors.lean](../compensation/Anchors.lean) · [Raw.lean](../compensation/Raw.lean) · [枚举](../compensation/enumerate.cpp) · [独立复算](../compensation/verify.py)
* [高分三角形](../compensation/Levels.zh.md)若是缺面，要另计共同见证。分层等度例阻止直接补链接，却被六类型移重排除。[Witness.lean](../compensation/Witness.lean) · [Wave.lean](../compensation/Wave.lean) · [levels.py](../compensation/levels.py)
* [任意三等分](../anchor/README.zh.md)有无条件必要式。有限最优图 $n=3\ell$ 时，横跨三组的面数至少是组内面总数的两倍，且至少为 $(5/3-\sqrt2)\ell^3$。尚不知超界时怎样找到违反它的割。[Bounds.lean](../anchor/Bounds.lean) · [Diagonal.lean](../anchor/Diagonal.lean)
* [固定锚点博弈](../anchor/Game.zh.md)要求同一分布控制所有重赋权。合法表可有表内最大密度 $5/9$ 而博弈值更高。满支撑最优时二值相等，这条路线仍可用于最小加权反例。[Fan.lean](../anchor/Fan.lean) · [example.py](../anchor/example.py)

## 5　哪些缺面统计能传到极限？

**链接覆盖。** 令 $\tau_x$ 为链接 $L_x$ 的最小三角形顶点覆盖数，$\alpha_x$ 为独立数。目录中 218 类均有 $\sum_x\tau_x<\sum_x\alpha_x$，但 26 类出现反向的单根。[覆盖判据](../links/cover/README.zh.md)与[跨规模复制](../links/echo/README.zh.md)给出渐近最优序列上的必要式

$$
\liminf_n n^{-2}\sum_x(\tau_x-\alpha_x)\ge\tfrac98(P-5/9).
$$

若能在一列渐近最优图上证明左侧非正，就能推出 $P=5/9$。不同序列之间比较时，复制侧还要控制与同阶最优的面数差为 $o(n^2)$。[Cost.lean](../links/cover/Cost.lean) · [Catalogue.lean](../links/cover/Catalogue.lean) · [复制构造与反例](../links/echo/Construction.zh.md) · [Algebra.lean](../links/echo/Algebra.lean) · [replay.py](../links/echo/replay.py)

|进一步的问题|已有结果及限制|
|---|---|
|能否只挑一个根？|[低共度端点](../links/grove/README.zh.md)若共度至多 $n/3+o(n)$ 且根链接有内部仅缺 $o(n^2)$ 边的三角形覆盖，对无界阶面数最优子列就足够。[Batch.lean](../links/grove/Batch.lean) · [挑根反例](../links/grove/Trap.zh.md)|
|五点七面能否作单调量？|[见证图](../links/witnesses/README.zh.md)的边对应五点七面。七点等面数翻转能让旧样本消失，也有新样本产生，反向时总数增加。[Cover.lean](../links/witnesses/Cover.lean) · [Six.lean](../links/witnesses/Six.lean) · [trade.py](../links/witnesses/trade.py)|
|能否通过等面数翻转消掉七点障碍？|[七点判据](../links/README.zh.md)要求渐近最优序列上指定图案密度趋零。目录中含图案的八个 13 点代表均可一次等量换行消去图案并增大 $M$。[逐例交换与局部反例](../links/Trades.zh.md) · [Seven.lean](../links/Seven.lean) · [trades.py](../links/trades.py)|
|怎样给单弧面与共享缺面定价？|[单弧重建与联合复制](../links/valve/README.zh.md)在 218 类找到定向，尚无一般存在性证明。[Price.lean](../links/valve/Price.lean) · [Transfer.lean](../links/valve/Transfer.lean) · [三色缺面加点界](../links/chainlink/README.zh.md)依赖三种双色面全满。[Chain.lean](../links/chainlink/Chain.lean)|
|更强的换行约束可用在哪里？|[接近链接独立数的共度行](../links/shore/README.zh.md)有平均一致性。[Edit.lean](../links/shore/Edit.lean) · [有序表的联合翻转](../links/cap/README.zh.md)与[五字母排除](../links/swaps/five/README.zh.md)要求达到真实极值。[Flip.lean](../links/cap/Flip.lean) · [Edit.lean](../links/swaps/five/Edit.lean)|

## 复查边界

在仓库根目录用 Bash 分别运行 [流检验](../flips/flow/verify.sh)、[翻转宽度](../flips/width/verify.sh)、[等面数路径](../trade/verify.sh)、[三点补偿](../compensation/verify.sh)、[锚点](../anchor/verify.sh)和[七点判据](../links/verify.sh)。各子报告另列专项脚本。Lean 文件主要检查局部合法性、有限表和标量推导。用 `native_decide` 或编译执行的部分依赖编译器。目录完备性、同构穷举、图操作到计数的归约及极限论证仍有外部程序或书面步骤。以上结果未证明一般上界。
