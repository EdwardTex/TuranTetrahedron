# 可以直接使用的小图目录

[共同性质与枚举原理](../Examples.zh.md) · [研究导航](../README.md) · [检查程序](check.py)

|点数|[3](3.dat)|[4](4.dat)|[5](5.dat)|[6](6.dat)|[7](7.dat)|[8](8.dat)|[9](9.dat)|[10](10.dat)|[11](11.dat)|[12](12.dat)|[13](13.dat)|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|最优面数|1|3|7|14|23|36|54|75|102|136|174|
|非同构代表|1|1|1|1|4|6|2|20|40|4|138|

每个文件一行一张图，按枚举器输出顺序，第一行编号为 0。空格分开不同的面，每个十六进制字符是一个顶点，`a,b,c` 表示 10、11、12。例如 `210` 表示无序面 $\{0,1,2\}$。每行只列实面。导出时去除了行尾空格。

## 先做一个实验

在仓库根目录运行 `python3 -B guide/examples/check.py`，只需 Python 3.10 以上的标准库。程序在每张图上检查面数、无四面体、同阶奇数面四点集总数相同，以及每张面至少被两对强制。前一项共同性质仍是[有限观察](../../links/parity/README.zh.md)，后一项有[一般证明](../../links/socket/README.zh.md)。程序对冲突图递归计算最大独立集。包含与不包含某顶点的最优值相同时，取两个分支的强制点交集。见 [Lean 局部核验](../../links/socket/Core.lean)。

若要自己换一个统计量，可以在本目录执行以下片段。这里数 12 点四张代表图中各有多少四点集恰含一面。

~~~python
from itertools import combinations
from check import graphs

for faces in graphs(12):
    print(sum(sum(e in faces for e in combinations(q, 3)) == 1
              for q in combinations(range(12), 4)))
~~~

输出依次是 0、9、12、15。把 `== 1` 改成 `% 2 == 1`，四个结果都变为 336。

## 重新生成并比对目录

在仓库根目录运行以下命令。工作目录与现有数据分开。

~~~bash
set -eu
work=$(mktemp -d)
g++ -O3 -std=c++17 compensation/enumerate.cpp -o "$work/enumerate"
(cd "$work" && ./enumerate)
python3 -B guide/examples/check.py "$work"
for f in guide/examples/*.dat; do
    diff -Z "$f" "$work/$(basename "$f")"
done
~~~

[枚举器](../../compensation/enumerate.cpp)负责完备性与去同构。[目录核验说明](../../compensation/README.zh.md)列出其他交叉检查。直接读取这些文件只能验证所列代表上的性质。
