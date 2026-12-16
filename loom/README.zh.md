# 两层循环结构的链接补偿与移重

Anxin Tian、Huiwen Yang · 香港科技大学 · 2026 年 12 月 16 日

[English](README.md) · [一般上界](../cove/README.zh.md) · [仓库首页](../README.zh.md)

**适用范围**　旧侧有两个方向相反的循环层，每层内三种颜色等重。新侧类型和权重任意。这里研究一新两旧和两新一旧的联合极值。我们没有证明所有趋极值图列都存在足够大的这类旧侧。

## 模型与符号

[Board.lean](Board.lean) 将旧类型编号为 0 至 5。前面三类是第一层，颜色是编号模三。一对异色点中，若有第一层点就按颜色加一画箭头，否则按减一画。三个位置不全同色，也没有一个位置同时指向另外两个时才是面。允许重复类型。已核验旧侧无四面体，且对每个指定层号三元组，27 种颜色选择中有 15 个面。

每个新点 i 给出旧侧链接 $L_i$，允许环。每对新点 i 和 j 给出旧侧共同邻域 $S_{ij}$。只要求旧面不能在链接中成为三角形，且 $S_{ij}$ 在 $L_i\cap L_j$ 中独立。21 位掩码按 $00,01,02,03,04,05,11,12,\ldots,55$ 的顺序从最低位起编码。共同邻域的第 k 位表示旧类型 k。

令 $a=5/9$。在归一化的新旧两侧独立有放回抽样，记一新两旧成面概率为 $\ell$，两新一旧成面概率为 $r$。下文写 $D=9(a-\ell)$ 和 $G=9(r-a)$。两层的相对质量是 $(1+t)/2$ 与 $(1-t)/2$，其中 $t$ 非负，任意层可更重。方向编号 1 表示第二层较重，2 表示第一层较重。

## 经 Lean 核验的结论

设 $C=(18-2\sqrt6)/5$。

- [Bridge.lean](Bridge.lean) 的 `single` 给出单层 $G\le CD$，`paired` 给出等权双层 $G\le 2CD$。[Sharp.lean](Sharp.lean) 中 `Tie.admissible`、`valid` 和 `sharp` 给出等权双层的六种链接和正权分布，使 $D>0$ 且 $G=2CD$。该文件中的 D 和 G 均采用未乘 9 的单位。
- [Local.lean](Local.lean) 的 `Ridge.localBound` 证明，对于 $0\le 6t\le1$，存在 $q\ge0$ 满足

$$
(1-t)^2 q\le4D,\qquad 16(1-6t)(G-8q)^3\le27D^2.
$$

  当 $16t\le(1-t)^2$ 时还有 $tG\le2D$。在该区间且 $t>0$ 时，最佳线性系数是 $2/t$。[Lower.lean](Lower.lean) 的 `Witness.strict` 对任意 $Kt<2$ 给出 $G>KD$ 的四类型例子，两个方向都适用。系数在 $t=0$ 处不连续。
- [Family.lean](Family.lean) 的 `Family.scaled` 给出两组精确例子，$D=t^3/2$ 且 $G=t^2(3+c t)/4$，第一层较重时 $c=0$，第二层较重时 $c=-1$。

## 移重

[Clip.lean](Clip.lean) 使用未乘 9 的单位。令 A 为两旧层质量之差的绝对值，B 为较轻层质量的两倍，Z 为新侧质量。A 对应较重层单独的分布，B 对应两层等权的分布。对两种分布分别记亏损为 D、R，收益为 G、K。E 为交叉亏损，H 为新侧内部的三次超额。定义

$$
F(A,B)=H+3Z^2(AG+BK)-3Z(A^2D+2ABE+B^2R).
$$

`clip` 在质量与三项亏损非负、$G\le CD$、$K\le2CR$ 的假设下给出

$$
x=\min(A,CZ/2),\quad y=\min(B,CZ),\quad
F(x,y)\ge F(A,B)+3Z((A-x)^2D+(B-y)^2R+2(AB-xy)E).
$$

`contract` 将较小区域上的密度上界作为假设。`barrier` 证明若两个方向的超额度均为正，则 $A+B<3CZ/2$。这些标量定理明确列出其输入，未把任意一般三图自动转换成两层模型。

## 复算

[Types](Types.lean)、[Common](Common.lean)、[Full](Full.lean) 及 128 份分组检查覆盖全部 21 位链接，先核对目录，再用简单计数排除可省略的组合。[Gram](Gram.lean) 核验余下 777 种链接间的二次域内积，[Pay](Pay.lean) 将其汇总。[Pivot](Pivot.lean)、[Ridge](Ridge.lean)、[Joint](Joint.lean) 处理等权时零亏损的九种链接及其余项。

使用 Lean 4.19.0 和锁定版本的 Mathlib。有限核验依赖 `native_decide` 和 Lean 编译器。可设置 `LOOM_JOBS` 指定并发数，默认为 8。见[核验日志](check.log)。

```bash
sha256sum --quiet -c SHA256SUMS
bash check.sh --cache
```
