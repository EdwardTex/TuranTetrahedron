# Turán 四面体问题的七点与八点联合证书

**Anxin Tian、Huiwen Yang**<br>
香港科技大学（HKUST）<br>
2026 年 12 月 15 日

[English](README.md) · [中文证明与实验](20261214_TuranDense.md) · [英文证明提纲](PROOF.md) · [核验日志](checks/)

## 12 月 15 日的计算辅助上界

$$
\pi(K_4^{(3)})\le
\frac{6053530130996449121662107919173531119}{10859130661642128402938056554572409752}
<0.557459921942.
$$

[中文证明与核验记录](fusion/20261215_Fusion.md) · [复算命令](fusion/README.md) · [Lean 实数变分与极限证明](fusion/formal/Transfer.lean)

七点端点表和八点拼接已通过整数重放。Lean 的密度定理仍要求为每个无四面体输入构造证书，证明抽样恒等式和逐行界。端到端形式化尚未完成。Lidický 和 Volec 的[表 2 及文献 30](https://arxiv.org/pdf/2610.33850#page=4)另列私人通信中的 0.55733。这里不主张世界纪录。

## 12 月 14 日的仿射证书及固定矩阵下的分离

[此前的仿射证书及中文证明](affine/README.zh.md) 给出的计算辅助候选上界为

$$
\pi(K_4^{(3)})\le \frac{301237472486587007}{540371501481299682}
\approx 0.5574636553941432.
$$

保留 [Brian Daley 第三步](https://github.com/brian-egra/turan-tetrahedron-0557467) 的全部 Gram 因子，二阶项和五点驻定项使用同一未知密度，重调权重并加入 16 个稠密子图筛选。28 行见证及对照证书将相同矩阵下无筛选逐行方法的最优阈值限定在 $[0.557463710,0.557463716]$。四面体猜想尚未解决，结果待外部复核。

新证书运行 **OMP_NUM_THREADS=16 ./affine/run.sh** 和 **lean affine/Affine.lean**。见[核验记录](affine/replay.log)及[方法来源](affine/README.zh.md)。Lean 覆盖部分代数引理。

## 早期基于 Jeong 等模型的实验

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
