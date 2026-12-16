# 一般 Turán 四面体密度的七点证书

Anxin Tian、Huiwen Yang · 香港科技大学（HKUST） · 2026 年 12 月 16 日

[English](README.md) · [动态翻转及局部最优反例](../sail/Flips.md) · [返回中文主页](../README.zh.md) · [环境与耗时](Timing.md)

对任意无四面体三图，计算辅助证明给出

$$
\boxed{\pi(K_4^{(3)})\le\frac{1074985655044200422}{1929053190885091829}<0.557260764050.}
$$

本轮重新优化了整数系数，沿用 Tide 的 Lean 命名空间。上界与 $5/9$ 仍相差约 0.001705208494。这个结论不需要定向或分组假设。猜想仍未解决。[此前的七点证书](../tide/README.zh.md)另行保存。

## 七个独立位置的证书

### 为什么可以用一个未知密度

固定一张有限简单无四面体三图 $H$。给顶点赋概率权，令 $q$ 为独立抽三个位置成面的概率在整个单纯形上的最大值。重复顶点不成面。最大点存在，以下简称其分布为 $w$。对正权点做双向移重，各点的加权度都等于 $q$。均匀分布下 $6|E|/n^3\le q$，所以统一的 $q$ 上界给出所需的渐近上界。

取七个独立位置得到三图 $G$。在每种位置排列下分布相同，因此可以用位置排列的平均。记 $e_{ijk}$ 为成面指示。对每个七点图给一个关于实变量 $z$ 的仿射分数 $C_G(z)$。其首项为 $|E(G)|/35$，其余项的期望在 $z=q$ 时均非负。

1. 给定若干根后在两组互不重叠的新位置上计算同一个向量值函数，取内积。条件均值是均值向量的平方模。六点项另随机忽略一个位置。
2. 固定四个或五个根，乘任意有符号根函数。若选其中一个根 $i$ 和两个新位置 $u,v$，则 $e_{iuv}-q$ 的条件均值为零。四根时还可用独立三点成面指示与 $e_{iuv}$ 的差。系数不必非负。
3. 固定四根后取关于单个新位置的任意实函数 $f$。用 $w_i(1\pm t f_i)$ 重乘后归一化，小 $t$ 时两者都可行。将两边的极值不等式清分母后相加，奇次项消去。二次项给出 $\mathbb E[(q-e_{XYZ})f(X)f(Y)]\ge0$。
4. 若 $f$ 非负，可直接以 $w_i f_i$ 重乘后归一化，得 $\mathbb E[(q-e_{XYZ})f(X)f(Y)f(Z)]\ge0$。全零时也成立。这就是 16 个筛选函数的贡献。

因此 $\mathbb E[q-C_G(q)]\le0$。这里所有条件取样都按原分布独立抽取，允许不同位置取到同一顶点。样本不可能出现四面体，故把分数逐行验证到所有七点类就足够。

### 有限计算

本稿使用 [Brian Daley 的 Step 3](https://github.com/brian-egra/turan-tetrahedron-0557467/tree/55621b5a6453d3f10259356152d9dcf6bf6cc77c) 的目录、基础整数因子及双重核验程序。随包保留上游文件和 MIT 许可。本项目已有的 [Affine](https://github.com/EdwardTex/TuranTetrahedron/tree/main/affine) 提供筛选项等输入。本轮沿用这套不等式，重新调整 36 组矩阵因子及 63 个有符号系数。双根附加项全部为零。没有把原八点的结论直接当成本轮七点不等式。

从 `upstream/verifier/certs/step3_exact.bin.xz` 解码后，因子乘 10，线性系数乘 100，加入 `delta.xz` 的小端有符号 64 位增量。前 63 个数对应线性增量，后续按原矩阵行优先顺序给每个因子加增量。所有新的 Gram 矩阵都由整数因子的转置乘自身得到。线性项和因子的合成规则见 `verify.py`。令 $M=200000000$，$D=10^9$，$L=557260814$，$B=2520M^2D$。逐行求
$$
l_G=B(L/D-C_G(L/D)),\qquad h_G=B(1-C_G(1)).
$$
检查每行 $h_G>l_G>0$。对任意实数 $z$，
$$
 B(D-L)(z-C_G(z))
 =zD(h_G-l_G)-(Lh_G-Dl_G).
$$
由于右侧斜率严格为正，只需取
$$U=\max_G\frac{Lh_G-Dl_G}{D(h_G-l_G)}.$$
如果 $q>U$，那么每行 $q-C_G(q)>0$，与期望不等式矛盾。仿射恒等式在端点之外仍成立，不需要预先假设 $q\ge L/D$。

核验共 1,295,600 个无标号七点类，两个端点各用两种实现比对所有行。筛选项直接解码面码与目录存储交叉核对。`Check.lean` 编译出的程序逐行读入整数余量，检查正性、增序及交叉乘法，并要求第 916 行取等。这个行号从零开始，只是此证书取最大值的行，不能据此推断有达到该密度的图。

**取等行。** 面码 `1825026049`。对 $a<b<c$ 的三元组依次按 $c,a,b$ 递增，从最低位开始。第 916 行的 13 个面包括 $012$，以及从 $\{0,1,2\},\{3,4\},\{5,6\}$ 各选一点组成的 12 个面。最大交点在这一行取得，低端点的最小余量在第 770920 行取得。第 916 行的两个余量为
$$l_G=6937756072638716794032,\qquad h_G=61492862580544181304000000000.$$
`Audit.tight` 在 Lean 内核中核验这两个整数。运行 `python3 witness.py` 可仅用 Python 标准库，从原始系数独立复算这张图的全部 5,040 个排列，并核对两个余量和最后的分数。

## 形式化范围

[Finish.lean](formal/Finish.lean) 中的 `Tide.tetrahedronDensity_le` 给出了无待证前提的上界。[Extremal.lean](formal/Extremal.lean) 用对称的零一张量表示简单三图，重复点位置取零，每个四元组的四个面指示乘积为零。分母是互异有序三元组数，极值密度定义为逐阶密度上确界的上极限。这样无需假设极值序列收敛。

* [Concrete](formal/Concrete.lean) 对实际分数证明 `Decomposes concreteRow`。[PieceEq](formal/PieceEq.lean) 证明快速整数实现与数学定义相等。Lean 直接累加 5,040 个排列，两个余量都按上述口径乘二，分数不变。[具体展开](formal/Verification.zh.md)
* [Coverage](formal/Coverage.lean) 检查全部 $2^{20}$ 个六点掩码和 $964\cdot 2^{15}$ 个七点扩展。[RawPrice](formal/RawPrice.lean) 用大整数打包和内核计算证明全表价格不等式。[OrbitMatch](formal/OrbitMatch.lean) 将排列和与表中整数连接，最后由 [Finish](formal/Finish.lean) 证明 `Priced concreteRow` 和上界。
* 目录覆盖和排列遍历使用 `native_decide`，依赖 Lean 编译器。核验脚本仅从随附的 Lean 文件编译这些计算模块。[公理清单与核验日志](theorem.log)列明依赖。外部程序生成输入和同构提示，Lean 验证所需性质。另有 [C++ 交叉检查](formal/audit_concrete.cpp)。

## 随机移重与加权度偏差

在有限简单无四面体三图上，令 $w$ 为任意概率向量，$q$ 为三次独立抽样成面的概率，$d_i$ 为固定第一个点为 $i$ 时成面的概率。定义 $D_w=\sum_i w_i |d_i-q|$。有

$$q+\frac{18}{5}D_w^2\le U.$$

因此 $q\ge5/9$ 时 $D_w<0.021763939$。取 $f_i=\operatorname{sgn}(d_i-q)$，一步将 $w_i$ 乘以 $1+\frac{12}{5} D_w(f_i-\mathbb E_w f)$，仍是概率向量，成面概率至少增加 $18 D_w^2/5$。等度时这个增益为零。[四点约束](formal/Cross.lean)、[三次多项式](formal/Curve.lean)、[移重](formal/Degree.lean)、[与一般上界合并](formal/Strength.lean)和[公理审计](strength.log)。

[有限检验族](formal/StrongGain.lean)还允许随机选择线性、二次和筛选检验。抽取后需要计算对应的矩 $x$，负值跳过，拒绝减益。线性检验用上面的步长并将 $D_w$ 换成 $x$，二次检验按 $(1\pm\mathbb E_w f)^3$ 的比例选符号后重乘 $1\pm f$ 并归一化，筛选检验按非负函数 $f$ 重乘后归一化。零总质量时跳过。若 $\theta=\mathbb E x\ge0$，期望增益至少 $18\theta^2/5$。这项定理未断言所有 $q>5/9$ 都有 $\theta>0$。将具体证书转换为抽样分布的说明见论文，四点例子由 [drift.py](drift.py) 用有理数复算。该算法不参与一般密度上界的证明。

## 复算

环境为 Linux x86-64、Bash、Make、G++ 13、OpenMP、Python 3.12、NumPy 1.26.4、Lean 和 Lake 4.19.0。从本目录执行以下命令可进行整数重放。

```bash
sha256sum -c SHA256SUMS
python3 -B witness.py
python3 -B drift.py
OMP_NUM_THREADS=8 bash replay.sh
```

完整形式化核验使用下列命令，首次安装固定版本 Mathlib 和缓存需联网。工作文件写入临时目录。`ORBIT_JOBS` 控制 112 组遍历的并发数，每个进程需预留数 GB 内存，另需给构建、目录和缓存留空间。降低并发会延长耗时。

```bash
bash formal/check.sh --cache
TIDE_AUDIT=2 ORBIT_JOBS=4 OMP_NUM_THREADS=8 bash replay.sh
```

`TIDE_AUDIT=1` 只到 [Assembly](formal/Assembly.lean)，最后的表项等式由 C++ 验证。日志包括[数值复核](replay.log)、[分析归约](formal.log)、[完整核验和最终定理](theorem.log)。

上游代码和数据沿用 [Brian Daley 的 MIT 许可](upstream/LICENSE)。第二套核验程序只在临时副本中将验证范围扩为全表。`proof.json` 的旧阈值用于核对基础输入，本次阈值由 `threshold` 给出。
