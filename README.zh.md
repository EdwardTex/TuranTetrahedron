# Turán 四面体问题与广义 Fon-der-Flaass 模型

**Anxin Tian、Huiwen Yang**<br>
香港科技大学（HKUST）<br>
2026 年 12 月 17 日

[English](README.md) · [一般密度证书](cove/README.zh.md) · [广义 FDF 的 Lean 证明](generalized-fdf/README.zh.md)

## [研究导航与阶段总结](guide/README.md)

**2026 年 12 月 17 日**　一般猜想仍开放。本仓库的[完整 Lean 上界](cove/formal/Finish.lean)给出 $5/9 \le \pi(K_4^{(3)}) < 0.557248268844$。尚无超界构造。

|从哪里开始|阅读路线|
|---|---|
|正面证明|[20 个上界节点](guide/Bounds.zh.md) · [精确分数与降幅](guide/Fractions.zh.md) · [其他工作的证明思路](guide/Related.zh.md)|
|反例和实例|[218 个小图代表](guide/Examples.zh.md) · [数据与示例](guide/examples/README.md) · [构造与随机搜索](guide/HistoryModels.zh.md) · [已排除的捷径](guide/README.md#已经排除了哪些捷径)|
|共同结构|[联合翻转与缺面补偿](guide/Flips.zh.md) · [平衡滑窗与五点移重](guide/Balance.zh.md) · [共度谱与平衡组](guide/Structure.zh.md)|
|复算与接续|[主仓库文档及 Lean 索引](guide/Files.zh.md) · [历史专题与 Lean 重放](guide/history/README.md) · [Cove 完整证明](cove/README.zh.md)|

## 四个点，三个问题

在纸上写下 A、B、C、D。每次圈出三个点，就选了一个**面**。比如 ABC 和 CBA 是同一个面。四个点一共能选出四个面，集齐它们就拼成了一个**四面体**。

三幅图最后都留下了三个面。试着找出每次少了 ACD 的原因。左图给出四个点，右边依次检查四个面。**绿色 ✓ 表示保留，橙色 × 表示不保留。**

### 1. Turán 四面体猜想 · 自己选面

![四面体的三个面 ABC、ABD、BCD 被保留，背面的 ACD 未选。](generalized-fdf/figures/turan.svg)

把 B 想成朝向你的塔尖。选了 ABC、ABD、BCD 后，再把背面的 ACD 补上，四面体就封闭了。所以这次只能选到三个面。

**要证明什么？** 现在给你很多个点，要求**任选四个点都至少缺一个面**。当点数越来越多，最多能选中全部三点组合的多少？

猜想的答案是 $5/9$，约为 **55.6%**。上图的 $3/4$ 并不矛盾。四个点时只需检查一组。点更多时，同一个面会被许多组四个点共用，所有组都要同时过关。

### 2. Fon-der-Flaass（FDF）猜想 · 让箭头选面

每对点之间可以画一支箭，也可以留空。原版不允许四个点恰好绕成一圈，且两条对角线都没有箭。下面用和第一题一致的“保留面”方式来读图。

**只看选出的三个点**。每个点都要碰到箭头，而且不能有一个点同时向另外两个点发箭。两条都满足就保留这个面。

![原版 FDF。ABC 和 BCD 各绕成一圈，ABD 的两支箭都指向 B，ACD 中 C 向 A 和 D 同时发箭。](generalized-fdf/figures/fdf.svg)

- ABC 和 BCD 中，三支箭首尾相连，都保留。
- ABD 中，A 和 D 都指向 B。两支箭可以指向同一个点，所以保留。
- ACD 中，C 同时指向 A 和 D，违反第二条规则，所以自动排除。

**要证明什么？** 当点数越来越多，按这些规则保留的面最多占 $5/9$。原论文习惯数被排除的面，所以同一个目标写成至少 $4/9$。[Bettens 的预印本](https://doi.org/10.5281/zenodo.24508905)报告了原版的证明。

**为什么恰好是 $5/9$？** 把很多点平分为红、蓝、黄三组。组内不画箭，组间按红 → 蓝 → 黄 → 红 画满箭。独立抽三次颜色，共有 27 种等可能的顺序。

|能通过规则的抽法|有多少种|
|---|---:|
|三色各一次，形成三支箭的环|$3\times2\times1=6$|
|两次同色，另一次是它指向的颜色，例如红、红、蓝|$3\times3=9$|

所以保留比例是 $(6+9)/27=5/9$。每组点数足够大时，抽三个不同点的比例也趋近这个数。这说明第一题的目标可以逼近，还需证明任何选面方法都无法在极限中超过它。

### 3. 广义 FDF 猜想 · 允许四环，再自己删面

![有向四环 A 到 B 到 C 到 D 再到 A。四个三点组全部通过箭头规则，这次手动删去 ACD。](generalized-fdf/figures/generalized.svg)

现在允许上图的四环。看右边的 ACD，这次是 **C → D → A**，它也能通过规则。四个面全都合格，恰好构成一个四面体！我们主动删去 ACD。换成更大的图，要让每组四个点都至少缺一个面。

**要证明什么？** 允许有向四环，再从合格的面里任意挑选。只要每四个点仍至少缺一个面，**当点数趋于无穷时**，能否证明保留比例最多为 $5/9$？

**试一试加权版。** 把 A、B、C、D 想成四袋一样多的点。独立抽三次袋子。两次抽中同一袋，就当作取到了袋里的两个不同点，它们之间没有箭头。即使袋子重复，任意四个位置也必须至少缺一个面。

按顺序抽共有 $4^3=64$ 种结果。哪些能通过箭头规则？删去 ACD 后又剩多少？

|抽到的字母|删面前合格|删面后保留|
|---|---:|---:|
|三个字母都不同。每个面有六种顺序。|$4\times6=24$|$3\times6=18$|
|一个字母出现两次。每支箭 X → Y 都让 XXY、XYX、YXX 通过。|$4\times3=12$|$4\times3=12$|
|三个字母都相同。三个点都碰不到箭头。|0|0|
|**合计**|**36**|**30**|

比如 AAB 能通过，因为两个 A 都指向 B。ABB 通不过，因为 A 同时向两个 B 发箭。图里只数三个字母都不同的面，得到 **4 个面里留 3 个**。抽袋子时还要算上重复字母，得到 **64 种抽法里留 30 种**。

[三个例子的 Lean 核验](generalized-fdf/GeneralizedFDF/Illustrations.lean) · [从同一组数据生成插图](generalized-fdf/Render.lean) · [已证明的情形](generalized-fdf/README.zh.md)

**三题的关系**可以从选面的自由度看出来。原版 FDF 固定了保留规则。广义 FDF 允许四环和删面。Turán 允许直接选任何面，连箭头都不需要。证明了箭头游戏的上界，还要处理那些没法用箭头表示的选法。

## 研究进展

|研究对象|本仓库的结论|验证范围|
|---|---|---|
|[一般无四面体三图](cove/README.zh.md)|计算辅助上界低于 0.557248268844|整数重放和 Lean 4 证明|
|[允许删面的加权定向模型](generalized-fdf/README.zh.md)|满足下述相邻概率条件或完全多部条件时，$p\le5/9$|Lean 核验了这两种情形与分数覆盖不等式|

本仓库仍将不加底图限制的广义 FDF 命题和一般 Turán 四面体猜想列为开放目标。定向表示带有额外结构。我们尚未将任意无四面体三图归约到这种模型。

## 广义 Fon-der-Flaass 模型

[Flynn Bettens 的预印本](https://doi.org/10.5281/zenodo.24508905)讨论没有诱导有向四环的定向图，报告了覆盖密度的渐近下界 $4/9$，取补后对应渐近上界 $5/9$。这里的有限加权模型允许诱导有向四环。对称面表可以删去候选面，并要求任意四个位置上的四个面值之和至多为 3。

[Lean 子项目](generalized-fdf/README.zh.md)证明了两种情形下的 $p\le5/9$。一是独立抽取的两点相邻的概率至多为 $10/21$ 或至少为 $2/3$，二是底图为完全多部图。两种情形都允许分数面值。[五类型反例](generalized-fdf/GeneralizedFDF/Separation.lean)表明，有些零一面表无法由相同类型集上的完整面表覆盖。[模型文件](generalized-fdf/GeneralizedFDF/Model.lean)把任意底图上的零一面表问题定义为 `GeneralizedFDF.Conjecture`。这里不主张首创性。

## 一般四面体密度

$$
\pi(K_4^{(3)})\le
\frac{219783668420166481}{394408885067163152}
<0.557248268844.
$$

[七点证书、证明和复算](cove/README.zh.md) · [Lean 上界定理](cove/formal/Finish.lean) · [此前的七八点证书](fusion/20261215_Fusion.md)

[Lean 4 定理](cove/formal/Finish.lean) 对一般四面体密度给出上界。期望分解与行价格已对同一个分数证明。目录覆盖和全表排列核验使用 `native_decide`，信任 Lean 编译器。[公理与日志](cove/theorem.log) · [联合翻转和随机收益](flips/Joint.md#联合翻转)

[加权度偏差与随机移重](cove/README.zh.md) · [Lean 定理](cove/formal/Strength.lean)

[经典三块占比至少 55% 时的移重定理与分层抽样](braid/README.zh.md) · [Lean 定理](braid/Extension.lean)

[双层链接的精确补偿系数与移重公式](loom/README.zh.md) · [Lean 上界](loom/Local.lean) · [达界构造](loom/Lower.lean)

[3 至 13 点的 218 个极值同构类共有的三点结构](compensation/README.zh.md) · [Lean 条件性上界](compensation/Anchors.lean) · [无需定向的判据](compensation/Raw.lean)

[链接三角形覆盖与独立数](links/cover/README.zh.md) · [至多删一点后精确恢复与双定向界](links/mixed/overlap/README.zh.md) · [218 个极值类的链接二染色](links/mixed/catalogue/README.zh.md) · [混合三角形补偿](links/mixed/README.zh.md) · [七点诱导构型与一般极值序列](links/README.zh.md) · [缺失三环的匹配及联合翻转](links/Cycles.zh.md) · [保面数翻转](links/Trades.zh.md) · [由跨组共邻域恢复有序构造](rows/README.zh.md)

### 只做有正收益的翻转，能找到全局最优吗？

[九点反例与任意规模构造](flips/README.zh.md)从固定点对的最优起点出发。9 个点时，每步都取当前最大收益仍可能停在 52 个面，而 54 个面可行。任意大规模下，只接受严格增益也可能走到无法再改进的较差终点。[九点 Lean 检查](flips/Nine.lean) · [十一类 Lean 检查](flips/Trap.lean) · [十个点对是最小值的条件](flips/width/README.zh.md) · [批量换邻域与增点](flips/width/Batch.zh.md)

12 个点上有一张 118 面的无四面体三图。只准删一个旧面时，任何新面都加不进去。若同时删两个特定的面，就能加进四个。同样的 12 个点上还有一张 136 面的合法三图。[例子及任意规模的证明](sail/Flips.md#动态翻转的局部最优障碍) · [Lean 核验](sail/formal/Flip.lean)

## 12 月 14 日的仿射证书及固定矩阵下的分离

[此前的仿射证书及中文证明](affine/README.zh.md) 给出的计算辅助候选上界为

$$
\pi(K_4^{(3)})\le \frac{301237472486587007}{540371501481299682}
\approx 0.5574636553941432.
$$

保留 [Brian Daley 第三步](https://github.com/brian-egra/turan-tetrahedron-0557467) 的全部 Gram 因子，二阶项和五点驻定项使用同一未知密度，重调权重并加入 16 个稠密子图筛选。28 行见证及对照证书将相同矩阵下无筛选逐行方法的最优阈值限定在 $[0.557463710,0.557463716]$。四面体猜想尚未解决，结果待外部复核。

新证书运行 **OMP_NUM_THREADS=16 ./affine/run.sh** 和 **lean affine/Affine.lean**。见[核验记录](affine/replay.log)及[方法来源](affine/README.zh.md)。Lean 覆盖部分代数引理。

## 早期基于 Jeong 等模型的实验

[中文证明与实验](20261214_TuranDense.md) · [英文证明提纲](PROOF.md) · [核验日志](checks/)

将七点证书中的旗矩阵、全局驻定乘子和归一化固定为 [candidate.json](candidate.json) 的取值。若只调整带根五点类型上的 90 个实数权重，并要求每行分母为正，逐行最大值必然严格大于 $0.557787487$。[64 行见证](barrier.json) 的正整数重数恰好消去全部 90 列，同时保留严格正的加权余量。

|实验|结果|
|---|---:|
|固定第一份证书，关闭三个筛选，保留原有权重|0.5577903649243696|
|固定同一背景，关闭三个筛选，允许任意符合条件的五点权重|严格大于 0.557787487|
|固定同一背景，加入三个筛选|0.5577868372295277|
|[另行优化矩阵、乘子和权重](comparison.json)，关闭三个筛选|0.5577868036301025|

该障碍针对给定证明方法，无法推出超图密度下界。最后一行说明，一旦允许矩阵改变，方法之间的全局分离仍需另证。

<!-- bounds:start -->
## 普通 Turán 四面体密度 · 国际公开上界排名

2026-12-16 · 按所列论文或公开证书的数值从小到大排列，每组作者列一项。分数向上取整至 12 位小数。仅比较普通密度，未穷尽全球结果。

|排名|上界|作者|证明与核验范围|
|---:|---:|---|---|
| **1** | **0.557248268844** | **Anxin Tian, Huiwen Yang (HKUST)** | **[整数证书 · Lean 4](cove/README.zh.md)** |
| 2 | 0.557466816168 | Brian Daley | [有理数证书](https://github.com/brian-egra/turan-tetrahedron-0557467) |
| 3 | 0.557522 | Bernard Lidický, Jan Volec | [表 2 上界列](https://arxiv.org/pdf/2610.33850#page=4) |
| 4 | 0.557788976679 | Gyeongwon Jeong, Seonghun Park, Seonghyuk Im, Joonkyung Lee, Hongseok Yang | [定理 1.1 · Lean 4](https://arxiv.org/pdf/2609.27495v2) |
| 5 | 0.561464687226 | Bitter Lemma | [精确阈值](https://github.com/bitterlemma/erdos-500) |
| 6 | 0.5615 | Rahil Baber | [第 5.1 节](https://arxiv.org/pdf/1201.3587#page=14) |

**另有报告值 0.55733。** Katsuki Fujisawa、Aldo Kiem、Sebastian Pokutta、Christoph Spiegel 的结果来自[表 2 和文献 30](https://arxiv.org/pdf/2610.33850#page=4)所列私人通信。未找到公开证明，单列供比较。[排名核对](comparison/README.md)
<!-- bounds:end -->

## 公开结果的比较

以下记录截至 2026 年 12 月 14 日查到的部分来源。我们复跑了本仓库的证书以及 Daley 的原始验证器，其他工作按原文或作者的公开仓库列出，未逐项独立验证。

|来源|报告的上界约值|证据范围|
|---|---:|---|
|[Jeong 等](https://github.com/taeyool/tetrahedron-turan)|0.557788976679|完整 Turán 密度定理的 Lean 证明|
|本仓库早期结果|0.557786803630|全量整数检查和局部 Lean 证明|
|[Hashimoto](https://github.com/ramuza0113-sketch/tetrahedron-turan-lean4/tree/b9599a38c62e0f333ab3509899ddd27a6058dc8a)|0.557734819949|整数检查和 Lean 引理|
|[Lidický 和 Volec，表 2 与第 4.4 节](https://arxiv.org/pdf/2610.33850#page=4)|0.557522|论文说明使用区间算术核验|
|[Daley](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c)|0.557466816168|[有理数证书记录](https://github.com/brian-egra/turan-tetrahedron-0557467/blob/55621b5a6453d3f10259356152d9dcf6bf6cc77c/verifier/step3_exact_cert.json)、整数检查和 Lean 引理|
|[本次更新](affine/README.zh.md)|0.557463655394|整数检查、全部排列交叉复核和局部 Lean 证明|

Lidický 和 Volec 另在[文献 30](https://arxiv.org/pdf/2610.33850#page=15) 标明，表中 0.55733 来自 Fujisawa、Kiem、Pokutta 和 Spiegel 的私人通信。这里单列其证据来源。我们不主张世界纪录或方法首创。

## 早期实验复现

使用小端 Linux、Python 3.12、C++17 编译器（可通过 `c++` 和 `g++` 调用）、GNU coreutils、Lean 4.19.0。每次扫描预留至少 1 GiB 临时磁盘空间。保持 Python 断言开启。

```sh
git clone https://github.com/EdwardTex/TuranTetrahedron.git
cd TuranTetrahedron
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=3 THREADS=32 ./check.sh
```

[核验脚本](check.sh) 顺序核对文件摘要、两份证书和三个 Lean 文件。每次扫描先以 964 个代表元覆盖 477,965 个合法六点标号图，再核验 13,051,375 条七点扩张，允许同构重复。开头的最大值尚未计入校正项。请核对两次扫描最后的分数与 `PASS`。并列最大时，多线程顺序可能影响输出的见证掩码。

本次复测使用 Linux x86-64、g++ 13.3.0、Python 3.12.3、NumPy 1.26.4、SciPy 1.12.0。两次扫描同时启动，各设 32 个线程。[筛选证书](checks/filters.log) 用时 72.316 秒，[重新优化的证书](checks/comparison.log) 用时 71.794 秒。[Lean 日志](checks/lean.log) 记录各文件的用时。

两个底层实现共享部分输入，交叉检查校正前的最大分子。只有第一个实现提供校正所用的全部逐行分子。Lean 已核验若干有限引理与展开后的整数等式。实数上的取极值、旗系数的图论语义、全量枚举及其与 Lean 数字表的对应仍由数学论证和外部程序承担。仓库提供复核输入与代码，未收录探索阶段的数值搜索轨迹。

## 来源

`search/` 和 `certificate/` 保留了 [Jeong 等固定版本](https://github.com/taeyool/tetrahedron-turan/tree/28b83b6f215cb886d2abdc89b33fdae3f17a7e3f) 中的一部分原始文件，见 [LICENSE](LICENSE) 与 [NOTICE](NOTICE)。两份证书以该七点模型为基础，重新优化七点因子、全局乘子并加入带根权重。运行时在临时目录中为生成的 C++ 程序增加记录功能。引用本仓库时请同时注明上游工作。
