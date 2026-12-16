# 将均衡循环三块的质量降至 55%

Anxin Tian、Huiwen Yang · 香港科技大学（HKUST） · 2026 年 12 月 16 日

[English](README.md) · [一般密度上界](../cove/README.zh.md) · [中文主页](../README.zh.md)

这是有结构假设的结论。没有证明一般四面体猜想。一般上界的证明独立于此目录。

## 模型和主定理

[Extension.lean](Extension.lean) 中的 `Extension` 有三个等权旧类型 0、1、2，总质量为 $x$，旧面为 $001,112,220,012$ 及其排列。位置可重复。新类型集 $V$ 任意有限，权向量 $z$ 非负，不要求驻定。记 $Z=\sum_i z_i$，$a=5/9$。

- $A_i$ 表示新点 i 在三个旧类型上的链接图，允许环。旧面不能成为该链接图中的三角形。
- $B_{ij}$ 是使 $ijc$ 成面的旧色 c 的集合，在 $A_i\cap A_j$ 中独立。
- $E_{ijk}$ 取值至多 1，循环置换不变。若 $B_{ij},B_{jk},B_{ki}$ 有公共旧色，则 $E_{ijk}\le0$。

对通常的零一面表，以上三条逐一排除恰有 1、2、3 个新点的四面体。缩减定理无需限制新侧内部的四面体。令 $v_i$ 为 $A_i$ 的有序边数，非环边计两次，$b=\sum_i z_i(5-v_i)$。$v_i\le5$。令

$$P(x,z)=a x^3+\frac{x^2}{3}\sum_i z_i v_i+x\sum_{ij}z_i z_j|B_{ij}|+\sum_{ijk}z_i z_j z_k E_{ijk},$$

$$F(x,z)=P(x,z)-a(x+Z)^3.$$

**缩减定理**（`Braid.Extension.shrink`）。若 $x\ge11Z/9$，存在 $0\le y\le z$（逐坐标），令 $Y=\sum_i y_i$，则

$$
 F(x,z)+\frac4{27}(x-11Z/9)^2 b\ \le\ F(11Y/9,y).
$$

严格超额时 $Y>0$，右侧归一化后旧侧质量恰为 $11/20$。因此可以把这种反例移到边界。若 $x+Z=1$，且所有边界分布的归一化密度有共同上界 $U\ge a$，则 `Braid.Extension.boundaryBound` 给出

$$P(x,z)+\frac4{27}(x-11Z/9)^2b\le a+(U-a)(20Z/9)^3.$$

上式将边界上界作为假设。没有把旧类型替换为任意三个普通顶点。

## 证明如何组织

1. [Masks](Masks.lean) 把三个混合禁令转成可计算条件。[Rows](Rows.lean) 验证所有 26 种合法链接和每对的 8 种候选集合，覆盖全部有序三元组合。[Data](Data.lean) 只存整数，向量与内积表的相等性由 [Gram](Gram.lean) 核验。
2. 以新点为根，取另外两次独立抽样对应的向量内积，期望非负。[Result](Result.lean) 得到在 $x=11/20,Z=9/20$ 时的联合不等式，旧侧平均度超额加上新侧逐点度超额的非负加权平均，至多为负的坏链接比例除以 120000。若新侧每点的度至少为 $5/9$，旧侧平均度必不超过 $5/9$。
3. [Path](Path.lean) 和 [Scale](Scale.lean) 证明沿 $x\mapsto x-hZ,\ z_i\mapsto z_i(1-h\lambda_i)$ 的三次展开和一次项非负，$0\le\lambda_i\le1$ 由链接种类决定。展开中先将修正项内的 Z 固定，实际 Z 下降只会使该项更大。[Escape](Escape.lean) 对任意 $\varepsilon>0$ 证明减去 $\varepsilon x$ 后，严格内部总有增益方向。[Cone](Cone.lean) 在闭盒与半空间的交集上取最大值，并消去 $\varepsilon$。[Consequence](Consequence.lean) 换算回面质量。
4. [Repair](Repair.lean) 与 [Sample](Sample.lean) 允许从一般面表中抽两套旧色代表，按实际丢失的链接和共同邻域计价。[Layers](Layers.lean) 与 [Coupling](Coupling.lean) 独立证明，对任意正整数层数，抽两个独立均匀层号后可唯一补出指定规则下的第三个层号。三对均为独立均匀分布，且每对中较小层号的奇偶性一致。这里的唯一性是固定前一层和输出后，另一输入唯一。两两独立不足以保持任意三元统计量。修补代价也未证明总能消去。

## 重放

使用 Lean 4.19.0、Bash 和 Python 3。首次运行可执行下列命令。计算使用 `native_decide`，信任基础包括 Lean 编译器。[日志](check.log) 记录逐模块耗时与公理。

```bash
sha256sum -c SHA256SUMS
bash check.sh --cache
```
