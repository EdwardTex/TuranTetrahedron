# 从共度行到极值结构

[返回研究导读](README.md) · [链接研究入口](../links/README.zh.md)

这条路线问的是，能否从许多不同的最优解里提取同一种可检验的结构，直接推出 $P=\pi(K_4^{(3)})=5/9$。目前最有用的两个入口是[三点平衡](../links/coupled/README.zh.md)和[第五个谱方向](../links/mesh/README.zh.md)。只需在一列趋于真实极值的图上满足其中一个条件。**两种条件的存在性都还没有证明。**

## 1　先选对研究对象

在 $n$ 点无四面体简单三图上，记 $p=6|H|/n^3$，$h_{ij}=d(i,j)/n$，$h_{ii}=0$。这是有放回抽样，重复顶点不成面。$L_x$ 为根 $x$ 的链接，$N_{xy}$ 为与 $xy$ 成面的第三点集。

| 研究对象 | 可直接使用的性质 | 需要额外证明的步骤 |
|---|---|---|
| 同阶面数最优图 | 任何合法改图都不能净增面数。固定一对重选全部第三点，恰是求两链接交图的最大独立集 | 不能任取新权重仍假设原密度最优 |
| 固定面表上的最优权重 | 正支撑等度，共度二次型在零和方向半负定 | 严格负定还要排除保持最优值走到边界的方向。跨面表替换须另有最优性 |
| 普通极值序列 | $n\to\infty,\ p\to P$。其极限可用增点、移重和改选点对状态 | 密度趋于 $5/9$ 或只在附加禁图类内最优，均不足以调用真实极值性 |
| 二次择优的序列 | 先取 $p\to P$，再使 $S=\mathbb E h^2$ 趋于极值模型中的最大值。可逐阶最大化 $p+S/(3\sqrt n)$ 选图 | 这次选择可能改变原先观测到的平衡组或谱 |

[小阶共同谱与任意行数公式](../links/moments/Spectrum.zh.md)给出一个可继续检验的猜想。令 $D=(d(i,j))$，$Z$ 的每行是一个链接在无序点对上的指示，$A=ZZ^\top$，$k=\lfloor n/3\rfloor$。3 至 13 点的 218 个代表及任意完整有序变号族均满足

$$
A\succeq kI,\qquad A+D\succeq0,\qquad v^\top Dv\le-k\|v\|^2\quad(v\perp\mathbf1),
$$

并有同一个非零零和向量使 $Av=kv,\ Dv=-kv$。217 个代表能用两点之差，剩余七点例需四点见证。该性质对一般有限最优图仍待证。原始矩阵的特征值随归一化改变，不能据此推出极限谱间隙。见 [Lean 目录检查](../links/moments/Catalogue.lean)与[平方和代数](../links/moments/Row.lean)。

## 2　交换极限与链接替换

[极限模型与保零转换](../links/README.zh.md)从有限诱导分布取极限。三点分别带独立点种子，每对另有独立种子。末层成面概率若在零一之间，改取正支撑指示仍保禁令且能增密，所以在极值处已经是零一值。对点对种子分布做一阶变分，共度 $h(x,y)$ 不再读取该对种子，**面位本身仍可能读取它**。

有两种处理方法。圆周坐标相加可把点对种子写进扩充的点变量，保持密度及零概率禁令，并随标签数增加逼近有限样本分布。若另行最大化 $S$，[符号变分](../links/tilt/README.zh.md)直接消去面位中的点对随机性。[交互项与迹](../links/trace/Noise.zh.md)说明前一种转换可能增加共度算子的迹，使用秩判据时要注明在哪一步取秩。

在只读点的极值模型中，若普通图 $J$ 的三角形都落在原图缺面上，它就可作为新点的链接。加小质量新点得 $\int J\le P$。取等时，对一小块根先清内部边，再把各根对外邻域换成更重的独立集，便推出

$$
d_J(y)=\alpha(J\cap L_y),\qquad h(x,y)=\alpha(L_x\cap L_y)\ge\max\{\alpha(L_x),\alpha(L_y)\}.
$$

这里 $\alpha$ 按概率质量计，等式几乎处处成立。[取等行](../links/shore/README.zh.md)把这个原理传回普通极值序列。标记 $d(x,y)\le\max(\alpha_x,\alpha_y)+o(n)$ 的点对，$\alpha_x$ 为有限链接独立数。同时含两条以上标记对的实面仅有 $o(n^3)$ 张。若按同一根的独立数标记，该根各标记行的第三点集在总平均下接近。见 [Edit.lean](../links/shore/Edit.lean) 与 [Energy.lean](../links/shore/Energy.lean)。[共度间隙判据](../links/shore/Gap.zh.md)还需排除中间共度，才能推出 $P=5/9$ 及经典三分稳定性。两层反向例有共度 $1/2$ 而两端独立质量都是 $1/3$，说明这一步有实际障碍。

### 从根链接直接找证人

* [三角形覆盖](../links/cover/README.zh.md)允许各根独立选集。令 $\tau_x$ 为命中 $L_x$ 全部三角形所需的最少点数，则 $\liminf n^{-2}\sum_x(\tau_x-\alpha_x)\ge(P-5/9)/2$。[跨规模复制](../links/echo/README.zh.md)进一步把一列图的[复制收益](../links/echo/Construction.zh.md)与另一列的覆盖成本比较。前者须距同阶最优仅差 $o(n^2)$ 张面。见 [Cost.lean](../links/cover/Cost.lean) 与 [Algebra.lean](../links/echo/Algebra.lean)。
* 单根可从[六叶图案](../links/One.zh.md)、[两组独立点及缺边分配](../links/peel/README.zh.md)或[低共度点对](../links/grove/README.zh.md)着手。普通面数最优图若有 $h_{xy}\le1/3+o(1)$ 且 $L_x$ 有内部只缺 $o(n^2)$ 条边的三角形覆盖，就够了。[反例](../links/grove/Trap.zh.md)说明最小共度对的选择与根的选择都要检查。见 [Bounds.lean](../links/grove/Bounds.lean)。
* [七点条件](../links/README.zh.md)从同格近克隆提取定向，以根链接中诱导的 $K_{2,2,2}$ 和叶点对之间的一致性检测障碍。八个 13 点最优解已有这种图案。[双根八点和十二点条件](../links/cliques/README.zh.md)改为两根共享完全多部链接。若两类图案都渐近消失，则得 $P=5/9$ 及到有序变号族的编辑稳定性。见 [Arrows.lean](../links/Arrows.lean) 与 [Charge.lean](../links/cliques/Charge.lean)。
* 若仅能排除八点图案，可继续查[入邻域缺面与出入度](../links/inlet/README.zh.md)。例如除 $o(n)$ 个根外，链接独立数均至少 $(7/24-o(1))n$ 就够。相关计数见[影图度平方](../links/shadow/README.zh.md)、[六点十四面](../links/circuit/README.zh.md)和[见证图](../links/witnesses/README.zh.md)。五点七面对应中心缺面两个见证之间的一条边。计价时可以检查哪些样本因联合修改而消失。见 [Ledger.lean](../links/inlet/Ledger.lean) 与 [Cover.lean](../links/witnesses/Cover.lean)。

若手中已有全图一致的部分定向，可用[链接二染色](../links/mixed/catalogue/README.zh.md)和[删一点恢复](../links/mixed/overlap/README.zh.md)的有限证人做对照。[混合三角形补偿](../links/mixed/README.zh.md)允许某些根链接出现三角形，但需要核对平均出度、三角形方向和低出度根的附加条件。[无弧图的弦性](../links/wake/README.zh.md)与[沿无弧对比较出邻域](../links/wake/Transport.zh.md)研究允许单弧面时的规则，须限制有源实面和符合规则却缺失的面。小图的定向未必就是极限里从近克隆提取的定向。见 [Rows.lean](../links/mixed/Rows.lean)、[Algebra.lean](../links/wake/Algebra.lean) 及[翻转导读](Flips.zh.md)。

## 3　共度谱与移重

把 $G_n=((p-h_{ij})/n)$ 的正特征值降序排列为 $\lambda_j^+$，缺项补零。原交换极限的核 $G=P-h$ 半正定，消灭常数。若 $G$ 秩为 $r$，可写成 $G(x,y)=\langle u(x),u(y)\rangle$。保持质量和谱向量均值的有界双向扰动，一次、二次项均为零。若三次项不为零，某个方向就能增密。因此整段保持最优。再比较各点度，极化得到两个此类方向的混合限制。

| 可检验条件 | 已得到的结论与证明入口 |
|---|---|
| 普通极值性 | [第二项](../links/twoletters/README.zh.md)一致离零。删去任意小比例的点后，剩余任意两条共度行的凸组合与常数 $p$ 有统一均方间隔。[Link.lean](../links/twoletters/Link.lean) |
| $\lambda_3^+\to0$，后来放宽至 $\lambda_4^+\to0$ | [二维分析](../links/plane/README.zh.md)及[排除恰好秩三](../links/quad/Geometry.zh.md)给出 $P=5/9$ 和到经典均衡循环三分的 $o(n^3)$ 编辑距离。[四字母表](../links/quad/Table.zh.md)与 [Local.lean](../links/quad/Local.lean) |
| $\liminf\lambda_5^+=0$ | [第五项判据](../links/mesh/README.zh.md)由原点的极小凸表示取得至多五字母，保留每个词的均值，包括重复字母。只推出密度结论。[两层反向例](../links/quad/README.zh.md)已有四个正方向。[Proof.lean](../links/mesh/Proof.lean) |
| $\liminf(p-A_n-\sum_{j=1}^5\lambda_j^+)=0$，$A_n=n^{-2}\sum_x\alpha_x$ | [迹判据](../links/trace/README.zh.md)先证明下极限非负。取等才把提升后的秩压到五以内，按相同链接合并、再移重到至多六类。[六类表](../links/sixstep/README.zh.md)用最小支撑严格负定和链接替换筛去最后一种支撑大小。[Compare.lean](../links/sixstep/Compare.lean) |

[局部移重](../links/mesh/Local.zh.md)把换权后的密度和第五项损失用原共度估计，适用于固定表最优权重或有限面数最优图。[交替符号族](../links/mesh/Test.zh.md)表明，即使允许非均匀局部权重，这个估计需要的两个误差仍可能无法同时趋零。见 [Transfer.lean](../links/mesh/Transfer.lean)。

二次择优另有[二阶矩判据](../links/moments/README.zh.md)。对平均点质量受 $C/n$ 控制的两套随机权重，平均链接在期望平方范数下趋同，等价于共度行外积的加权均值趋同。再最大化 $\mathbb E(1+h)^{-1}$ 后，才可要求存在平均代价趋零的逐点配对。见 [Moments.lean](../links/moments/Moments.lean)。

## 4　平衡组怎样产生有序表

对不同点组成的组 $A=(a_i)$ 和概率权 $w$，定义

$$
R(A,w)=\frac1n\sum_x\left(\sum_i w_i h_{a_i x}-p\right)^2,\qquad s_2=\sum_i w_i^2 .
$$

每组最小化 $R$ 是凸二次规划。允许组内点相关，三点不必成面。要从有限图传到极限，须控制抽到各点的边缘概率。只找到一个低误差组通常不够。

**归约过程。** [三组联合改选](../links/seedgrid/README.zh.md)对组权和点对状态分别使用驻定性。共根两对同时改选的混合差是根处两个向量变化的负内积，且不读第三对状态。[有限状态压缩](../links/seedgrid/Reduction.zh.md)和[任意多组的共同规则](../links/twoletters/Reduction.zh.md)把组内位置当作字母，每个点独立抽字母和均匀时间。按时间排序，三字及三对的独立状态决定面位。任意四字词及六枚允许状态都要通过禁令。归约保证有一张达到 $P$ 的表，原图的全部诱导分布未必保留。见 [Stationary.lean](../links/seedgrid/Stationary.lean)。

| 表的额外信息 | 已完成的范围 |
|---|---|
| 无点对随机性的确定有序表 | [三点](../links/tilt/README.zh.md)、[四点](../links/four/README.zh.md)到[五点](../links/swaps/five/README.zh.md)的有限图入口使用二次择优。四字母表对任意权重都有 $5/9$ 上界。五字母结论要求表达到 $P$，经过[相邻交换](../links/swaps/README.zh.md)、[子集等重筛查](../links/swaps/arithmetic/README.zh.md)及联合替换。[Four.lean](../links/four/Four.lean) 与 [Check.lean](../links/swaps/five/Check.lean) |
| 有随机状态，每个词的平均面位对位置置换不变 | 有限秩可带来这种对称性，参看[三字母的排块证明](../links/plane/Table.zh.md)。[联合改选](../links/cap/README.zh.md)曾将五字母压到[九个确定类型](../links/cap/Five.zh.md)以内。后来[展开再逐对替换](../links/mesh/README.zh.md)直接处理五字母，无须先分类所有九类型。[Flip.lean](../links/cap/Flip.lean) 与 [Expand.lean](../links/mesh/Expand.lean) |
| 普通极值性，允许均值依赖次序 | [三点平衡](../links/coupled/README.zh.md)去掉了先前[诱导五环等图案](../links/pentagon/README.zh.md)的额外条件，仍沿用[外部点限制](../links/pentagon/Proof.zh.md)。若存在至少 $bn$ 个不交三点组，$b>0$ 固定且平均 $R\to0$，则 $P=5/9$ 且组权趋于等分。证明见[内部位联合改选](../links/coupled/Proof.zh.md)与 [Balance.lean](../links/coupled/Balance.lean) |

[任意组长的近等号定理](../links/current/README.zh.md)进一步允许组间重叠。要求 $\mathbb ER\to0$、每点平均权重至多 $B/n$，组长增长时还要[排序权重尾部一致消失](../links/current/Transfer.zh.md)。若 $P>5/9$，则存在与组长无关的 $\epsilon>0$ 使 $\Pr(s_2>1/3-\epsilon)\to0$。因此 $\limsup\mathbb E s_2\ge1/3$ 已足够。沿均值趋于 $1/3$ 的子列，排序权重平均趋于 $(1/3,1/3,1/3,0,\ldots)$。见 [Flow.lean](../links/current/Flow.lean)。

[五点多尺度估计](../links/pulse/README.zh.md)适用于普通极值性。若 $P>5/9$，五点组每点平均权重至多 $B/n$，且 $\sqrt{P-p}+\sqrt{\mathbb ER}\le a^L$，则前 $2^L-1$ 项正特征值的平方根之和至少为 $c\sqrt L$。这里 $0<a<1,\ c>0$ 可依赖 $B$，$L$ 须充分大。见 [Tree.lean](../links/pulse/Tree.lean)。[两种变号例](../links/pulse/Order.zh.md)同有三点平衡和密度 $5/9$，前者谱尾为 $j^{-2}$ 量级，后者仍是无限秩却有指数衰减上界。不能只靠平衡推出快速衰减。

另有两条不同的抽样入口。[奇偶判据](../links/parity/README.zh.md)对随机三点行检查跨行切片奇偶及一行全有或全无的概率。[三点共度和](../links/rowsums/README.zh.md)只需一组三点，但另要求最大共度比例不超过 $2/3+o(1)$、外列和极差与最小共邻交集比例趋零。去掉切片奇偶条件后仍有 17 面例。见 [Collision.lean](../links/parity/Collision.lean) 与 [Diagonal.lean](../links/rowsums/Diagonal.lean)。

## 5　四字母随机表的剩余分支

这里继续研究达到 $P$ 且**未假设逐词均值对称**的表。经过[同字母分类](../links/twoletters/README.zh.md)、[联合改选](../links/coupled/Proof.zh.md)及[三段改选](../links/current/README.zh.md)，内部只余空表和异或型。对异或字母可选自己的时间方向，三个同字母点恰在第一点发出的两枚内部位不同的时候成面。复制源点并复用同一跨状态，若某个内部位可以成面，称该状态活动。两个时间次序下每个跨状态都活动才称满弧。

1. [共享删面成本](../links/chainlink/README.zh.md)允许经典等部背景删彩虹面，但保留循环双色面。[一个异或分支](../links/chainlink/Xor.zh.md)据此限制有三个接收者时的权重。[按端点向量分组](../links/chainlink/Directions.zh.md)后每个次序至多保留一个方向。四字母恰有两个异或时可编号为异或 $0,1$、内部空 $2,3$，保留方向为 $01,02,12,13,23,30$。见 [Chain.lean](../links/chainlink/Chain.lean) 与 [Directions.lean](../links/chainlink/Directions.lean)。
2. [同时移重并改选内部位](../links/twinflow/README.zh.md)用配方保留二阶代价，排除前五弧同时满。[后续状态改选](../links/flatbit/README.zh.md)只需前四弧同时满即可排除，也单独排除四字母等重。见 [Square.lean](../links/twinflow/Square.lean) 与 [Flat.lean](../links/flatbit/Flat.lean)。
3. [两状态与权重限制](../links/hinge/README.zh.md)证明两个异或字母之间固定次序至多两种有效状态。仅靠四点禁令有三状态反例。四字母双异或分支按比例写权重为 $(1,y,a,b)$。若 $30$ 满，则 $01,02$ 满，$12,13$ 至少一条不满，且 $1/2\le y<1$、$1/2\le a\le b\le1$、$y\le3a/2$。见 [Hinge.lean](../links/hinge/Hinge.lean) 和[整数复算](../links/hinge/audit.py)。

**仍需解决两层问题。** 在表内要处理非等重、部分发弧的分支，尤其要分开检查 $30$ 满和不满。即使完成四字母分类，回到一般问题仍要证明有足够多低误差小组，或从不存在这类小组导出矛盾。文中 Lean 链接指向相应的有限计算或代数步骤。交换表示、极限传递、可测选择及多处组合推导依赖原报告的文字证明，尚无端到端的普通猜想形式化。
