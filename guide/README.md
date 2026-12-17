# Turán 四面体研究导航

[中文首页](../README.zh.md) · [English](../README.md) · [主仓库报告与 Lean 索引](Files.zh.md) · [历史专题与 Lean 索引](history/README.md)

**阶段总结 · 2026 年 12 月 17 日。** 每四点至多选三个面，问大图最多能选多大比例的三元组。经典循环三分给出下界，本仓库当前的[一般上界定理](../cove/formal/Finish.lean)给出

$$
\frac59\le \pi(K_4^{(3)}) \le
\frac{219783668420166481}{394408885067163152}<0.557248268844.
$$

**猜想仍开放。** 上界距离目标约 0.001692713288。未找到严格超过 $5/9$ 的合法渐近构造。下面用“反例”时会写清它反驳哪条断言。

## 先选一个问题

|想了解什么|先读|再打开一个具体例子|
|---|---|---|
|第一次接触这个问题|[四点选面的三个图例](../README.zh.md#四个点三个问题)|[有向四环为什么必须删面](../generalized-fdf/GeneralizedFDF/Illustrations.lean)|
|为什么同阶最优图有很多种|[218 个代表的共同性质](Examples.zh.md) · [数据与可运行示例](examples/README.md)|12 点有四类最优图，各自含三面的四点集数量不同，含奇数面的四点集均有 336 个。[奇偶计数](../links/parity/README.zh.md)|
|如何从一个点对开始翻转|[联合翻转、缺面共享与覆盖](Flips.zh.md)|[九点贪心停在 52 面](../flips/Nine.lean)，[三对合改增至 53 面](../flips/flow/NineFlow.lean)，同阶最优为 54 面。|
|能否绕开构造分类|[最小支撑、平衡滑窗和五点移重](Balance.zh.md) · [共度谱、三点平衡与有序表](Structure.zh.md)|[平衡组判据](../links/coupled/README.zh.md)和[第五个正特征值判据](../links/mesh/README.zh.md)分别给出足够条件，存在性尚未解决。|
|上界每一步怎么来的|[本项目 20 个节点](Bounds.zh.md) · [精确分数与改进量](Fractions.zh.md) · [其他工作的证明路线](Related.zh.md)|从 [Cove 第 916 行](../cove/witness.py)到 [1,295,600 类的完整核验](../cove/formal/Verification.zh.md)。|
|怎样直接寻找反例|[加权构造和随机搜索](HistoryModels.zh.md) · [复制与增密](Examples.zh.md)|[有序复制五点星](../links/echo/star.py)可以打破固定选择的上限，仍低于 $5/9$。|
|旧方向有哪些能接着做|[分区与联合补偿](HistoryCuts.zh.md) · [诱导清单与谱](HistoryStructure.zh.md) · [构造与受限模型](HistoryModels.zh.md)|[六类型表](history/pools/check.py)达到 $5/9$，却能阻止某种重分区策略。[复算全部 125,580 种组合](history/pools/gaps.py)|

## 哪些结论可以直接用

**一般上界。** [Cove](../cove/README.zh.md)用最优权重下的驻定、二阶变分、非负重赋权和条件平方给七点图计分。完整密度证明使用 `native_decide`，依赖 Lean 编译器。[抽样到上界](../cove/formal/Transfer.lean) · [最终定理](../cove/formal/Finish.lean) · [公理记录](../cove/theorem.log)。[随机移重收益](../cove/formal/StrongGain.lean)和[联合翻转收益](../flips/Joint.md)是独立研究线。

**无须三色的极值必要条件。** 固定点对 $xy$，若 $xuv,yuv$ 都是面，就把 $uv$ 记为冲突边。同阶最优图中 $N_{xy}$ 必是冲突图的最大独立集。更强的是，每张面至少有两对在所有最大独立集中都保留第三点。否则两次等量替换共删一面，合并可净增一面。[证明](../links/socket/README.zh.md) · [Lean 局部核验](../links/socket/Core.lean)。怎样把这种逐面强制性累积成密度差仍待解决。

**条件性 $5/9$。** 先分清输入是同阶最优图、固定面表的最优权重，还是真实极值序列。可从[高分面判据](../compensation/Pairs.zh.md)、[链接三角形覆盖](../links/cover/README.zh.md)、[广义 FDF 已证情形](../generalized-fdf/README.zh.md)分别进入。每条路线都要保留原文的前提。

**有限证据。** [目录的生成和检查](../compensation/README.zh.md)覆盖 3 至 13 点。目录完备性依赖外部枚举。有限图的 $|E|/\binom n3$ 超出 $5/9$ 很常见。若要靠吹胀简单图证伪，必须验证无四面体且 $6|E|/n^3>5/9$，或给出对应的非均匀权重。允许重复类型成面时还须检查所有标签重复的四位置。

## 已经排除了哪些捷径

|原设想|证据与结论|现在还值得做什么|
|---|---|---|
|单对或固定少数点对总能增面|[十一类型族](../flips/width/README.zh.md)在每类至少 171 点时最少需要十对才可增面。[局部分类](../flips/width/Local.lean)|允许标记点互供第三点。[随机标记](../flips/Joint.md)在这一族可精确算出期望，尚无普适保证。|
|独立改多行，收益直接相加|[共享成本](../flips/flow/README.zh.md)和[三次项](../flips/width/Cubic.zh.md)展示相互影响。[代数核验](../flips/width/Algebra.lean)|同时核对新四面体、共删面与新增面。|
|等量翻转总让局部见证单调减少|[五点七面见证](../links/witnesses/README.zh.md)有反向增加例。[复算](../links/witnesses/trade.py)|寻找对整个交换类有效的次级目标。|
|所有取等图都能分成同一种简单模板|[六类型分区障碍](history/pools/Short.lean)与[九类型重复行障碍](history/rowlimit/README.md)分别否定指定简化。|用[覆盖、补偿](HistoryCuts.zh.md)直接控制剩余误差。|
|两侧内部密度小就够了|[两个混合项都可超过目标](history/shuttle/README.md)。[滑窗单次收支](history/swivel/Five.lean)等价于原目标。|不同窗口和移重方向共享同一张面表，研究其相容性。|
|八位置局部一致就能实现为大图|[局部伪分布与 53 类清单](HistoryStructure.zh.md)形成冲突。[局部核验](history/curve/README.md)|研究向更多位置的一致扩张。伪分布不构成超界图。|
|给固定证书继续补有限个校正就能到终点|[七点基础的定量限制](../fusion/20261215_Fusion.md)有明确的正分母和平均贡献条件。[复算](../fusion/obstruction.py)|改变基础，或使用跨尺度结构条件。|
|搜索输出的小数足以发布|[Affine 的插值基点错误](../affine/README.zh.md)曾产生 0.557463335，精确核验失败，已舍弃。|重建整数因子、扫描全表，证明从表到原问题的传递。|

[四字母双异或分支](../links/hinge/README.zh.md)目前只保留已核验的权重和状态限制。[Hinge.lean](../links/hinge/Hinge.lean) 没有排除全部 $3\to0$ 满弧。尝试合并不同符号的节省量时出现交叉项，不能把它们一概按同号计价。

## 复算与维护

下列命令从仓库根目录执行。快速检查不重新运行完整 Cove 证明。

~~~bash
python3 guide/index.py
python3 guide/check_links.py
python3 -B guide/examples/check.py
python3 guide/milestones.py
lean guide/Milestones.lean
python3 -B guide/history/pools/gaps.py
(cd cove && python3 -B witness.py)
~~~

- [完整一般上界核验](../cove/README.zh.md)需要单独运行全量命令，见[环境与耗时](../cove/Timing.md)。[广义 FDF](../generalized-fdf/README.zh.md)是独立项目。
- [历史文件重放](history/README.md)只编译保留的 Lean 模块。导读标明哪些步骤依赖文字证明、外部穷举或输入假设。[全部历史编译记录](history/replay.log)。
- 新结果应写清对象、前提、最小例子、失败情形、证明覆盖范围和复算入口。发布新证书时保留旧目录。更新[阶段数据](milestones.tsv)及[证明路线](Bounds.zh.md)后执行 `python3 guide/milestones.py --write`。新增已跟踪的正文或 Lean 文件后执行 `python3 guide/index.py --write`。外部数值比较另按[更新说明](../comparison/README.md)维护。
