# 一般上界是怎样逐步降下来的

[研究导航](README.md) · [精确分数和降幅](Fractions.zh.md) · [外部工作](Related.zh.md) · [最新完整证明](../cove/README.zh.md)

这里追踪普通密度的 20 个数值节点。表中小数统一向上取整至 12 位。**前后次序表示项目历史，不能读成 Lean 依赖链。** 例如，Fusion 用八点相容性，Nexus 重新求七点证书。只核验当前结论可以直接从最后一节读起。

- **记录**保留当时的结果或对照。没有单独的全套核验材料。
- **局部**有证明思路及部分代数、枚举或整数行检查。历史快照的 `values.txt` 仅摘录当时输出，无法代替完整输入。部分阶段另有可重放的外部程序。
- **完整**指 Lean 定理的结论直接涉及一般密度，假设中没有另留价格表或抽样分解。其计算信任范围见下文。

## 共同原理

固定有限简单无四面体三图 $H$，把独立有放回抽三次成面的概率最大化，记最大值为 $q$，最大点为 $w$。重复原顶点不成面。均匀权给出 $6|E(H)|/n^3\le q$，与通常面密度的差趋零。任意两个正权点之间都能双向移重，于是所有正权点的链接概率相等，按权平均即为 $q$。

从 $w$ 独立取七个位置，所得图 $G$ 一定无四面体。将面数除以 35，再加上若干期望非负的项，得到仿射函数 $C_G(q)$。常用的四种项如下。

|理由|可以加什么|当前形式化入口|
|---|---|---|
|固定根后，两组新位置条件独立|同一函数在两组上的内积，平均后是条件均值的平方范数|[Gram](../cove/formal/Gram.lean)|
|支撑上的度相等|根函数乘 $e_{iuv}-q$，期望为零，系数可正可负|[optimal_moments](../cove/formal/Transfer.lean)|
|用 $1\pm t f$ 同时试两种移重|归一化后清分母、相加消去奇次项，得 $\mathbb E[(q-e_{XYZ})f(X)f(Y)]\ge0$|[variation](../cove/formal/Transfer.lean) · [GramSound](../cove/formal/GramSound.lean)|
|对非负 $f$ 用 $w_i f(i)$ 归一化|得 $\mathbb E[(q-e_{XYZ})f(X)f(Y)f(Z)]\ge0$，零质量时也成立|[Filter](../cove/formal/Filter.lean)|

这里 $e$ 为成面指示，$X,Y,Z$ 是独立新位置。只要每行在 $q>U$ 时满足 $q-C_G(q)>0$，就与 $\mathbb E[q-C_G(q)]\le0$ 矛盾。这个原则解释了为什么能用小图证明任意规模的上界。它没有要求某个七点最优图出现在极值图中。

## 从筛选实验到重新拟合

|序号与阶段|数值|具体做法和证据|
|---|---:|---|
|01 起始七点|0.557787666210|**记录**。沿用 Jeong 等的七点旗平方和驻定约束。[早期报告](../20261214_TuranDense.md)保留项目起始分数，勿与外部论文原数值混用。|
|02 三筛选|0.557786837230|**局部**。固定四根，按外点与根诱导的类型选子集，用重赋权后的密度至多为 $q$ 添加三项。[证明](../PROOF.md) · [筛选程序](../filters.py) · [Dense](../Dense.lean) · [日志](../checks/filters.log)|
|03 重调对照|0.557786803631|**局部**。去掉筛选，重选旗矩阵、全局乘子和根权重，再做有理数逐行比较。[参数](../comparison.json) · [核验器](../verify.py) · [日志](../checks/comparison.log) · [求和引理](../Aggregate.lean)|
|04 Affine|0.557463655395|**局部**。切换到 Daley Step 3 的固定因子。二阶项和五点驻定项代入同一个未知 $q$，增加 16 个筛选，插值求交点。[报告和复算](../affine/README.zh.md) · [Affine](../affine/Affine.lean)|
|05 Refit 中间|0.557461957492|**记录**。放开矩阵后的中间迭代，第 0 行控制阈值。[日志首行](history/global-refit/values.txt)。下一行的 Lean 常量仅对应定稿。|
|06 Refit|0.557460853509|**局部**。保留 16 个筛选，重拟合 36 组 Gram 因子和 63 个有符号系数，整数化后比较两端点。控制行变为 42511。[Bound](history/global-refit/Bound.lean) · [Check](history/global-refit/Check.lean)|
|07 Branches|0.557460042932|**局部**。继续优化同一族。试加双根约束，最终较好的证书中双根系数全零。[报告](../fusion/base/20261215_Branches.md) · [Bound](../fusion/base/Bound.lean) · [Check](../fusion/base/Check.lean) · [独立的链接联合约束](../fusion/base/Coupling.lean)|

**对照实验给出的边界。** 在 02 的固定背景中关掉筛选，原权重约得 0.5577903649243696。即便自由调整 90 个五点权重，[64 行正整数组合](../barrier.json)也能消掉全部列，迫使正分母方法的最大值严格超过 0.557787487。见 [BarrierNumbers](../BarrierNumbers.lean) 与 [聚合](../Aggregate.lean)。03 说明放开背景后这个障碍就失效了。04 的[另一组 28 行](../affine/README.zh.md)只把该固定因子下无筛选方法的最优值夹在 $[0.557463710,0.557463716]$。07 带双根的另一份证书约为 0.5574600516712241，优化路径也变了，不能断言双根无用。

## 从七点面数到八点相容性

设 $K$ 为七位置面数，$C_j$ 表示交恰好 $j$ 个位置的有序不同面之对数。记 $V$ 为随机点对的加权共度方差。固定第一组三位置，第二组有 $4,18,12$ 种选择。独立性、驻定性和共度二阶矩分别给出

$$
\mathbb E(K,C_0,C_1,C_2)=(35q,140q^2,630q^2,420(q^2+V)).
$$

因此当 $q\ge5/9$ 时，$\mathbb E[(K-5)(K-20)]=1190q^2-840q+100+420V\ge50/81$。只混合面数 5 和 20 的行就不能实现这个期望。这是 09 能越过 08 障碍的具体原因。

|序号与阶段|数值|具体做法和证据，均为局部核验|
|---|---:|---|
|08 Center|0.557460040598|加零均值项 $t(K-35q)$。面数 5 和 20 的两行限制最优一维系数。在 $5/9$ 处分离出 3,089 行。[Center](history/global-center/Center.lean) · [Limit](history/global-center/Limit.lean)|
|09 Support|0.557460040228|用上面的联合矩约束校正清单内各行，对表外统一估计。[Joint](history/support/Joint.lean) · [分数](history/support/values.txt)。另有支撑缩减结论，只有在清单外概率趋零等条件下才能用。|
|10 Sharp7|0.557460039760|固定五根，从其余两位置和指定根读出 $e_{iuv}-q$。每行 $21\times5=105$ 项，对清单重新定价，表外保留统一误差。[Global](history/sharp7-global/Global.lean) · [另一路受限定理](HistoryStructure.zh.md)|
|11 Lift4|0.557460039554|每种五根选择再比较两个单点扩展，加入条件平方。每行 21 个根集。这里不用四位置限制。[Bound](history/lift4/Bound.lean) · [分数](history/lift4/values.txt)|
|12 Sheet|0.557460034663|八位置删一点会得到八张相关的七点表。按共同六根拼接扩展，对清单外质量再给一条线性约束，与七点式联立。[Balance](history/sheet/Balance.lean) · [Check8](history/sheet/Check8.lean) · [摘录](history/sheet/values.txt)|
|13 Fusion|0.557459921942|把八次删点余量和六根条件内积、驻定差放进同一行。全在表内有 5,075 个代表，混合行另估。[详细证明](../fusion/20261215_Fusion.md) · [目录](../fusion/Catalog.lean) · [预算](../fusion/Budget.lean) · [合并](../fusion/Fusion.lean) · [带前提的传递](../fusion/formal/Transfer.lean)|

**为什么停止只加局部项。** 强压原紧行 1147 的一次试验把控制权移到 3286，阈值约为 0.557474675774231。[Fusion 第 4 节](../fusion/20261215_Fusion.md)与[复算](../fusion/obstruction.py)给出更明确的限制。在那里固定的七点基础上，追加有限个在均衡三块上平均贡献非负的校正、合并分母保持正，逐行方法仍严格高于 $5/9$。若差距至多 $10^{-6}$，追加平均分母至少为基础的 1903.48 倍。允许重选基础系数时没有这个统一结论。

另一组早期手稿分别检查了 [170 行的仿射退化](history/global-flags/AffineBarrier.lean)和[八位置线性约束](history/global-flags/Joint.lean)。前者涉及指定七位置族在目标附近的恒零行。后者在 649 行上测试取等分布允许的普通平方，加入一个指定驻定差后可作带符号表示。带符号展开还缺正性，不能当成有效平方证书。外部线性代数计算没有全部收入快照。

## 回到七点，重新求因子

设一块因子为 $F$，一行对应对称矩阵 $W_i$。把因子改成 $F+Z$ 后，该行增量恰为 $2\langle FW_i,Z\rangle+\langle W_i,Z^\top Z\rangle$。用非负乘子处理接近阈值的行，先拟合线性部分，再代回二次余项。全表扫描发现新越界行就补入。最终使用整数因子重建 Gram 矩阵。浮点轨迹只帮助找系数。

|序号与阶段|数值|具体做法和证据|
|---|---:|---|
|14 Nexus|0.557418861101|**局部**。按列统计 $P_j=\sum_{i,k}\lvert(W_i)_{jk}\rvert$，用与 $\max(P_j,0.0005)^{-\omega}$ 成比例的步长缩放。控制行 1279720。[Check](history/nexus/Check.lean) · [传递](history/nexus-formal/Transfer.lean) · [拼接支线](history/nexus-formal/Join.lean)|
|15 Nimbus|0.557327893517|**局部**。用近几轮乘子的加权平均估计二次项代价，再调列权。控制行 916。[Bound](history/nimbus/Bound.lean) · [Check](history/nimbus/Check.lean) · [传递](history/nimbus-formal/Transfer.lean) · [联合替换](history/nimbus-formal/Join.lean)|
|16 OrbitX|0.557288248267|**局部**。固定部分坐标为零时，用缓存逆矩阵的 Schur 补更新主子系统，降低更换活跃约束的成本。控制行 723137。[Check](history/orbitx/Check.lean) · [传递](history/orbitx-formal/Transfer.lean) · [共度支线](history/orbitx-formal/Rim.lean)|
|17 Sail|0.557273690317|**局部**。继续求解和整数化。低端点余量最小是 281604 行，控制交点的是 103 行。外部程序从面码生成余量。[报告](../sail/README.zh.md) · [Check](../sail/Check.lean) · [传递](../sail/formal/Transfer.lean)|
|18 Tide|0.557263479491|**完整**。更新系数，第 145 行控制。把目录覆盖、排列和、价格和抽样分解接到密度定理。[报告](../tide/README.zh.md) · [核验说明](../tide/formal/Verification.zh.md) · [Finish](../tide/formal/Finish.lean)|
|19 Brook|0.557260764050|**完整**。替换整数增量并重验全表。控制行移至 916，低端最小为 770920。[报告](../brook/README.zh.md) · [核验说明](../brook/formal/Verification.zh.md) · [Finish](../brook/formal/Finish.lean)|
|20 Cove|0.557248268844|**完整**。同一不等式族再调系数。控制行仍为 916，低端最小移至 150。[报告](../cove/README.zh.md) · [核验说明](../cove/formal/Verification.zh.md) · [Finish](../cove/formal/Finish.lean)|

## 复算一个具体例子，再看完整定理

Cove 取 $D=10^9,L=557248292,B=2520\cdot200000000^2 D$。计算 $l=B(L/D-C_G(L/D))$ 和 $h=B(1-C_G(1))$。每行 $h>l>0$，所以 $q-C_G(q)$ 斜率为正，零点为 $(Lh-Dl)/(D(h-l))$。取所有行的最大零点就得到上界。**低端余量最小的行不一定控制零点，因为斜率也会变。**

第 916 行从零编号，面码为 `1825026049`。取 $012$ 与从 $\{0,1,2\},\{3,4\},\{5,6\}$ 各取一点组成的 12 个面。运行 [witness.py](../cove/witness.py) 得

~~~text
l = 3287928416665441098240
h = 62865077992918801560000000000
U = 219783668420166481 / 394408885067163152
~~~

这一行只说明该证书不能报出更小的值。全局证明还要核验其余行和期望分解。

1. [Score](../cove/formal/Score.lean) 与 [Concrete](../cove/formal/Concrete.lean) 把上面的抽样论证落实到具体分数。[Extremal](../cove/formal/Extremal.lean)处理一般密度。
2. [Coverage](../cove/formal/Coverage.lean) 核对 1,295,600 类的覆盖。[PieceEq](../cove/formal/PieceEq.lean) 与 [OrbitMatch](../cove/formal/OrbitMatch.lean) 将排列和接到具体表项。[RawPrice](../cove/formal/RawPrice.lean) 验证价格。
3. [Finish](../cove/formal/Finish.lean) 中的 `Tide.verifiedUpperBound` 给出精确分数。这里沿用早期命名空间。目录和排列使用 `native_decide`，依赖 Lean 编译器。[公理清单与日志](../cove/theorem.log) · [全量复算命令](../cove/README.zh.md)。

**与翻转的关系。** 上界用移重最优性产生不等式。它不需要找到能增密的合法换面序列。[随机移重](../cove/formal/Strength.lean)和[检验族收益](../cove/formal/StrongGain.lean)另给定量结论，还缺对整个超界区间的正收益保证。[联合翻转](Flips.zh.md)直接改变面集，主要贡献是必要条件和操作边界。

## 同期覆盖支线

[四位置计价](history/global-sharp/Sharp.lean)研究覆盖每张面的零一点对集 $D$，用度排序和路径计数导向 $3d-p\ge2d^{3/2}$，其中 $d$ 为点对命中概率。[有向四环分数覆盖](history/compensation/Compensation.lean)控制定向二部图中重叠的四环，后续应用见[广义 FDF](../generalized-fdf/README.zh.md)。这些独立结构论证不参与上表的数值比较。更多分区失败例见[历史导读](HistoryCuts.zh.md)。
