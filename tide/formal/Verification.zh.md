# Tide 七点证书中的期望恒等式

## 验证范围

`Concrete.lean` 中的 `Tide.concreteDecomposes` 已对实际载入的整数表导出 `Decomposes concreteRow`。这条结论量化了所有有限无四面体三图与整个概率单纯形上的所有权重，包含零权重。`PieceEq.lean` 中的 `Tide.piece_eq` 把单个有序掩码的可执行计算与相同的 `baseScore` 对齐。两条定理的 `#print axioms` 均只有 `propext`、`Classical.choice`、`Quot.sound`。这部分不需要抽样结果为互异顶点，不需要依赖本机判定。

`Priced` 另需目录覆盖与全行比较。在使用 `native_decide` 的版本中，完整定理的信任基础还包括 Lean 编译器及本机执行，`#print axioms` 会显示 `Lean.ofReduceBool`。独立的 C++ 复核可用于比较两种实现，绝不能代替这一步。

## 具体分数

`Score.lean` 用整数对 $(a,b)$ 编码 $a+qb$。取 $D=10^9$、$L=557263529$，两个整数松弛量是
$$
\ell=-Da-Lb,\qquad h=-Da-Db.
$$
这里分数已经包含 $M^2(H_{456}-q)$，其中 $M=200000000$。对 $7!$ 个排列求和，故两个整数松弛量是外部按 $2520$ 归一化的表中数值的两倍。交叉相乘时，分母和分子都加倍，上界不变。`Score.clearing` 证明
$$
Lh-D\ell-qD(h-\ell)=D(D-L)(a+qb).
$$

取 $e=H_{456}$，$a_0=\alpha(0123)$，$a_1=\alpha(4012)$，$b_0=\beta(40123)$。DS4 对应 $a_0(e-q)-a_1(e-q)$，F5 对应 $b_0(e-q)$。把两个有序根沿全体排列换元，就得到参考实现的写法。首项的根不与末三点相交，可用独立性消去，第二项与 F5 使用一阶移重等式。`Moment.lean` 证明有序表达式与对称矩表达式一致。

| 模块 | 两个有序旗标 | 检验项 |
|---|---|---|
| 0 | 123 和 456 | 六点 Gram，忽略位置 0 |
| 1 | 1234 和 1256 | 六点 Gram，忽略位置 0 |
| 2 | 12345 和 12346 | 六点 Gram，忽略位置 0 |
| 3 | 0123 和 0456 | 七点 Gram |
| 4 | 01234 和 01256 | 七点 Gram |
| 5 | 012345 和 012346 | 七点 Gram |
| 6 | 01234 和 01235 | 二阶移重，乘以 $q-e$ |

`MatrixSound.lean` 以任意尺寸的整数因子逐行做内积，并在共享同一有序根类型时取值。`matrix_gram` 证明该计算等于各坐标的乘积之和。`GramSound.lean` 和 `Gram.lean` 将这七类情况分别接到平方项或二阶项上。十六个三阶过滤器各取 01234、01235、01236 的指示函数之积。`Filter.lean` 证明位与操作得到完全相同的非负线性组合。

## 输入和重放

在正式仓库的 formal 目录执行 `python3 make_concrete.py`，需要上级目录的 `witness.py`、`proof.json`、`threshold`、`branch.json`、`delta.xz` 和上游因子。该程序生成两份输入。Lean 读取 `score.dat`，每个小端数字单元采用十个基数 90 的可打印字符。头部存十六个非负过滤器权重、十六个四点系数、1024 个五点系数和 1024 个过滤器位集。从单元 2578636 开始，按七个模块及 1024 个根掩码依次存秩、列数、列映射偏移和因子偏移。未使用的根类型秩为零。含符号数据加上 $2^{63}$ 存放。`concrete.bin` 供独立复核使用。

| 文件 | SHA-256 |
|---|---|
| score.dat | `ad82cabbc3af31c5a0b1566bdd4f477a845528c4ed53b3650851559b8b95b1db` |
| concrete.bin | `5cd39a8a747eb931666f07787d90f0e8827c671b806a29e987e8de68e0752e0f` |

`audit_concrete.cpp` 需要 Linux x86-64 小端、OpenMP，以及目录文件 `rows.dat` 与整数表 `table.lo`、`table.gap`。它同时对比可打印数据和二进制因子，并逐图按 5040 个排列重新求值。

```bash
g++ -std=c++17 -O3 -fopenmp -mbmi2 audit_concrete.cpp -o audit_concrete
OMP_NUM_THREADS=8 ./audit_concrete
```
