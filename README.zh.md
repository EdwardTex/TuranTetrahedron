# Turán 四面体问题与广义 Fon-der-Flaass 模型

**Anxin Tian、Huiwen Yang**<br>
香港科技大学（HKUST）<br>
2026 年 12 月 15 日

[English](README.md) · [一般密度证书](fusion/20261215_Fusion.md) · [广义 FDF 的 Lean 证明](generalized-fdf/README.zh.md)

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

**要证明什么？** 即使允许这样的四环，再从合格的面里任意挑选，只要最后没有四面体，保留比例是否仍然最多为 $5/9$？

仓库研究的是这道题的**加权版**。可以把每个字母想成一袋点，袋子越大，抽到它的机会越高。独立抽三次，抽到同一袋时把它们当成袋内不同的点，彼此没有箭。即使一袋被抽中多次，任意四个位置仍要至少缺一个面。比如上图四袋一样大，64 种有序抽法中有 36 种原本合格，删去 ACD 的 6 种顺序后留下 30 种。这个 $30/64$ 和左图四个不同字母的 $3/4$ 用了不同的抽法。

[三个例子的 Lean 核验](generalized-fdf/GeneralizedFDF/Illustrations.lean) · [从同一组数据生成插图](generalized-fdf/Render.lean) · [已证明的情形](generalized-fdf/README.zh.md)

**三题的关系**可以从选面的自由度看出来。原版 FDF 固定了保留规则。广义 FDF 允许四环和删面。Turán 允许直接选任何面，连箭头都不需要。证明了箭头游戏的上界，还要处理那些没法用箭头表示的选法。

## 研究进展

|研究对象|本仓库的结论|验证范围|
|---|---|---|
|[一般无四面体三图](fusion/20261215_Fusion.md)|计算辅助上界低于 0.557459921942|整数重放和带条件的 Lean 归约|
|[允许删面的加权定向模型](generalized-fdf/README.zh.md)|满足下述相邻概率条件或完全多部条件时，$p\le5/9$|Lean 核验了这两种情形与分数覆盖不等式|

本仓库仍将不加底图限制的广义 FDF 命题和一般 Turán 四面体猜想列为开放目标。定向表示带有额外结构。我们尚未将任意无四面体三图归约到这种模型。

## 广义 Fon-der-Flaass 模型

[Flynn Bettens 的预印本](https://doi.org/10.5281/zenodo.24508905)讨论没有诱导有向四环的定向图，报告了覆盖密度的渐近下界 $4/9$，取补后对应渐近上界 $5/9$。这里的有限加权模型允许诱导有向四环。对称面表可以删去候选面，并要求任意四个位置上的四个面值之和至多为 3。

[Lean 子项目](generalized-fdf/README.zh.md)证明了两种情形下的 $p\le5/9$。一是独立抽取的两点相邻的概率至多为 $10/21$ 或至少为 $2/3$，二是底图为完全多部图。两种情形都允许分数面值。[五类型反例](generalized-fdf/GeneralizedFDF/Separation.lean)表明，有些零一面表无法由相同类型集上的完整面表覆盖。[模型文件](generalized-fdf/GeneralizedFDF/Model.lean)把任意底图上的零一面表问题定义为 `GeneralizedFDF.Conjecture`。这里不主张首创性。

## 一般四面体密度

$$
\pi(K_4^{(3)})\le
\frac{6053530130996449121662107919173531119}{10859130661642128402938056554572409752}
<0.557459921942.
$$

[中文证明与核验记录](fusion/20261215_Fusion.md) · [复算命令](fusion/README.md) · [Lean 实数变分与极限证明](fusion/formal/Transfer.lean)

七点端点表和八点拼接已通过整数重放。Lean 定理 `Fusion.tetrahedron_of_rows` 要求同一个八位置行函数同时满足 `Priced`（逐行不等式）和 `Decomposes`（期望残差的精确分解）。端到端形式化尚未完成。Lidický 和 Volec 的[表 2 及文献 30](https://arxiv.org/pdf/2610.33850#page=4)另列私人通信中的 0.55733。这里不主张世界纪录。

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
