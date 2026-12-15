# 允许删面的加权 Fon-der-Flaass 模型

**Anxin Tian、Huiwen Yang** · 香港科技大学（HKUST） · 2026 年 12 月 15 日

[English](README.md) · [仓库首页](../README.zh.md) · [Lean 入口](GeneralizedFDF.lean) · [公理审计](Audit.lean)

**开放目标**　任意有限加权定向图上，满足下述约束的零一面表是否都有 $p\le5/9$？[GeneralizedFDF.Conjecture](GeneralizedFDF/Model.lean) 定义了这一命题。本项目证明了部分情形和反例的必要条件。即使完整解决这个目标，还需要处理没有相应表示的一般无四面体三图。

## 模型

在有限类型集合上赋非负权，总和为 1。每对类型之间可以有一条弧，也可以无弧。不允许自环和双向弧。各位置**独立、有放回**地抽样。抽到同一类型的两个位置之间无弧。

用对称函数 $H(x,y,z)\in[0,1]$ 表示保留的面值。若三位置中有孤立点，或某一点同时指向其余两点，则该值必须为零。其余候选面允许部分或全部删除。任意四个位置都需满足

$$
H(x,y,z)+H(y,z,t)+H(z,t,x)+H(t,x,y)\le3.
$$

即使类型重复，这个约束也适用。零一面表中它禁止四面体，分数面表中它限制保留的总面值。密度记为 $p=\mathbb E H(X,Y,Z)$。

[Flynn Bettens 关于原 FDF 问题的预印本](https://doi.org/10.5281/zenodo.24508905) 在无诱导有向四环的假设下报告了覆盖密度的渐近下界 $4/9$，取补后对应渐近上界 $5/9$。另见 [Razborov 的工作](https://arxiv.org/abs/1008.4707)。这里允许诱导有向四环，其四个候选面的合计删减量至少为 1。我们不主张首创性。

## Lean 已证明的结论

令 $M(x,y)$ 为无弧指示，$b(x)=\mathbb E_Y M(x,Y)$，$\beta=\mathbb E b(X)$。随机两点相邻的概率为 $1-\beta$。定义

$$
g=\mathbb E[M(X,Y)M(X,Z)(1-M(Y,Z))],
$$

$$
D=\mathbb E[M(X,Z)\mathbf{1}_{X\to Y}\mathbf{1}_{Y\to Z}(1-H(X,Y,Z))].
$$

其中 $g$ 衡量无弧关系违反传递性的概率，$D$ 按所示顺序计算诱导有向二步路的删面质量。

|文件与定理|结论|
|---|---|
|[Model](GeneralizedFDF/Model.lean) 的 `counting`、`budget_with_gap`、`envelope`|通过加权计数给出保留删面损失与传递性缺陷的密度上界|
|[Model](GeneralizedFDF/Model.lean) 的 `dense` 和 [Sharp](GeneralizedFDF/Sharp.lean) 的 `sparse`、`loss_suffices`|若 $\beta\le1/3$、$\beta\ge11/21$ 或 $6D+2g\ge1/63$ 三者之一成立，则 $p\le5/9$|
|[Multipartite](GeneralizedFDF/Multipartite.lean) 的 `multipartite_bound`|无弧关系传递时，即底图为完全多部图时，$p\le5/9$|
|[Support](GeneralizedFDF/Support.lean) 的 `zero_gap_bound`|只需 $g=0$。允许零权类型违反传递性|
|[Sharp](GeneralizedFDF/Sharp.lean) 的 `GeneralizedFDF.sharp`|三个等权类型的循环定向给出零一取等例，$\beta=1/3$ 且 $p=5/9$|

上述上界均适用于分数面表。合并二次上界与正权支撑归约，[反例必要条件](GeneralizedFDF/Support.lean)表明任何超界模型都要同时满足

$$
\frac13<\beta<\frac{11}{21},\qquad g>0,\qquad
\frac74\left(\beta-\frac37\right)^2+6D+2g<\frac1{63}.
$$

能否进一步排除这一区域内的所有反例仍是开放问题。

## 五类型分离例子

[GeneralizedFDF.separation](GeneralizedFDF/Separation.lean) 构造了一个五个等权类型上的零一面表。在**相同类型集**上，即使允许重新选定方向和权重，也不存在一个保留全部候选面的合法面表逐项覆盖它。逐项比较包括类型重复的三元组。

取有向圈 $0\to1\to2\to3\to0$，另加 $1\to4\to3$。保留所有满足 $x\to y$ 的 $xxy$ 型面，以及类型互异的四个面 $012,013,023,134$。重复类型的面迫使覆盖表保留上述六条弧。面 $134$ 和 $013$ 分别排除 1 与 3 之间的两种方向。于是完整面表必须保留 $123$，使 $0123$ 成为四面体。此结论未排除细分类型后的其他表示。

## 完全多部图证明的核心

[Pivot.Board.compensation](GeneralizedFDF/Compensation.lean) 研究完全二部图的定向。给各点赋非负权，两侧总权分别至少为 $L/2$，其中 $L>0$。记点 $x$ 的出邻点总权为 $d_x$。给每条有向二步路 $x\to y\to z$ 赋代价 $c_{xyz}\in[0,1]$，要求每个有向四环的四条连续二步路代价之和至少为 1。则

$$
\sum_x w_x\max(L-d_x,0)^2+
2\sum_{x\to y\to z} w_xw_yw_z c_{xyz}\ge L^3/4.
$$

如果有两个不同的部质量分别为 $a,b>1/3$，[Parts.heavy](GeneralizedFDF/Multipartite.lean) 取 $L=a+b-2/3$，以删面比例作为二步路代价，得到

$$
p+\frac34(a+b-2/3)(a-b)^2\le5/9.
$$

辅助引理 `Pivot.Board.two_heavy` 的前提包括损失估计和密度估计。完全多部图的证明从模型条件导出了所需估计。

## 构建与审计

需 Git、Bash 和带 Lake 的 Lean 4.19.0。[清单](lake-manifest.json) 固定了 Mathlib 及其依赖版本。在仓库根目录执行

```bash
cd generalized-fdf
./verify.sh --cache
```

首次运行需联网下载依赖和相应 Mathlib 缓存。依赖就绪后可运行 `./verify.sh`。脚本构建库并执行 `lake env lean Audit.lean`。审计检查所有导入的项目模块中安全声明的传递公理依赖。若依赖超出 `propext`、`Classical.choice` 和 `Quot.sound`，检查将失败。脚本还会用 [Lean 绘图代码](Render.lean) 从[已验证的例子](GeneralizedFDF/Illustrations.lean)重新生成首页的三张图，逐字节比对 SVG。脚本还会打印开放命题的定义和选定定理的公理列表。[一般四面体密度证书](../fusion/README.md)另有复核流程。

[核验日志](verify.log) · 2026 年 12 月 15 日在 Linux x86-64 上复测，依赖已按固定版本缓存。从空构建目录重编译本项目并审计 345 个安全声明，共耗时 102.646 秒。
