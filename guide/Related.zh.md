# 已有工作如何得到上界

[研究导航](README.md) · [本仓库逐步证明](Bounds.zh.md) · [公开数值的比较口径](../comparison/README.md)

这是一张方法对照表。下文引用作者论文或公开仓库中的结果，未独立重验全部外部证书。小数带“约”时只用于辨认版本。外部仓库链接指向上游，固定输入版本以本仓库每份证书的说明为准。

## 普通密度

**共同的想法。** 固定若干个有编号的根，在两个额外点集上分别计算相同的局部统计量。独立抽样使乘积的条件期望成为平方。把多个这样的平方加到面密度上，再逐一控制小图的最大得分，就有机会得到全局上界。差别在于选多少点、能否把极值性转成额外恒等式，以及如何保证数值误差不改变不等式方向。

|工作及入口|如何得到界|与本仓库的关系|
|---|---|---|
|[Razborov，四点禁构型](https://people.cs.uchicago.edu/~razborov/files/turan.pdf)|用旗代数和半正定规划控制局部密度。普通问题的约 0.561666 来自数值讨论。论文另有附加诱导禁形的精确定理。|普通问题、附加禁形问题的取样空间不同。参见[本项目诱导清单](HistoryStructure.zh.md)。|
|[Baber，§5.1](https://arxiv.org/pdf/1201.3587#page=14)|在六点尺度引入红蓝顶点标记及正则性约束，得到 0.5615。|为极值图施加额外约束提供了一条途径。|
|[Bitter Lemma 的精确证书](https://github.com/bitterlemma/erdos-500)|沿用 Baber 的 44 个类型、4,822 个正则性旗和 123 个计数图，重求乘子，以有理数检验，阈值约 0.56146468722544。|说明只调系数也能改善界。与本项目[固定背景对照](../20261214_TuranDense.md)有相似的实验问题。|
|[Jeong、Park、Im、Lee、Yang，定理 1.1](https://arxiv.org/abs/2609.27495) · [Lean 审计入口](https://github.com/taeyool/tetrahedron-turan/blob/main/AxiomCheckFullSevenConverged.lean)|在七位置联合使用旗平方和度驻定性，以割平面和列生成搜索。其[证书仓库](https://github.com/taeyool/tetrahedron-turan)给出 23 块共 780 个整数因子向量和完整 Lean 证明，结论小于 0.557788976679。|本项目[前三个节点](Bounds.zh.md)由这一模型出发，考察四根筛选和五点权重。|
|[Hashimoto，证书与验证程序](https://github.com/ramuza0113-sketch/tetrahedron-turan-lean4) · [Lean 目录](https://github.com/ramuza0113-sketch/tetrahedron-turan-lean4/tree/main/lean4)|使用高阶度驻定关系、五点核空间和密度区间细化。作者给出小于 0.55773482 的结果。Lean 核验层次关系、有限基和分数链，大表另有整数核验程序。|比较时要分开看代数、目录和全表三部分。|
|[Lidický、Volec，表 2](https://arxiv.org/pdf/2610.33850#page=4) · [§4.4](https://arxiv.org/pdf/2610.33850#page=10)|研究大型旗代数半正定规划的求解，使用 MPFI、MPFR 区间计算控制验证误差。普通密度上界列为 0.557522。|该表另列均匀密度和最小共度，不能移到普通密度一栏。带星的 0.55733 来自[私人通信条目 30](https://arxiv.org/pdf/2610.33850#page=15)，此处没有可逐步检查的公开证明。|
|[Daley，四步证书](https://github.com/brian-egra/turan-tetrahedron-0557467) · [Lean 整数链](https://github.com/brian-egra/turan-tetrahedron-0557467/blob/main/lean/TuranTetrahedron2026.lean)|在旗平方之上用二阶吹胀变分、高阶度驻定和区间二分。最后小于 0.557466816168。逐行验证另用整数程序。|[Affine](../affine/README.zh.md) 和后续七点证书继承 Step 3 的目录、基础因子与程序。[固定提交](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c) · [许可](../cove/upstream/LICENSE)|

## 一条可以逐步跟读的依赖链

[Daley 的原表](https://github.com/brian-egra/turan-tetrahedron-0557467)从六点开始，以下小数为近似值。

1. Step 0 在 964 个六点类上用普通平方和得 0.561665795，可把后续试探上端取为 0.5617。
2. Step 1 在七点上将未知最优密度放进给定范围，作 Picard 更新，得 0.558436130，所以下一轮可从 0.55845 开始。
3. Step 2 混合约束得到 0.557492907，把上端缩到 0.5575。
4. Step 3 在 $[0.557,0.5575]$ 处理剩余可能值，给出 $624362834107994791/1120000000000000000$。

本项目从 Step 3 **复用输入**。把两个参数统一为同一个 $q$，利用仿射性直接求各行零点。[本项目第 04 步](../affine/README.zh.md)先固定矩阵比较新增筛选，随后放开矩阵重新求因子。[Cove 的形式化](../cove/formal/Verification.zh.md)将所用的分数与整体密度定理相接，不要求读者将上游报出的数值当作公理。

## 另一类问题涉及定向图

[各类经典取等构造及 Fon-der-Flaass 的解释](https://arxiv.org/abs/1008.4707)使用覆盖问题的表述。四点至少含一个覆盖面，取补后即四点至多有三个面。因此覆盖密度下界 $4/9$ 对应补图上界 $5/9$。Razborov 在底图满足附加条件时得到目标值。另有[原 FDF 预印本线索](https://doi.org/10.5281/zenodo.24508905)，本次未能独立读取全文，详见[项目已有来源说明](../generalized-fdf/README.zh.md)。

本仓库允许有向四环，并在候选面中付出删面成本。[模型](../generalized-fdf/GeneralizedFDF/Model.lean)给出精确定义。[完全多部情形](../generalized-fdf/GeneralizedFDF/Multipartite.lean)与[其余已证范围](../generalized-fdf/README.zh.md)有明确前提。[五类型分离](../generalized-fdf/GeneralizedFDF/Separation.lean)说明同一类型集上未必能用完整面表覆盖。还缺把任意普通极值图归入可处理模型的论证。
