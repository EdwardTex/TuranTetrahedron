# cloth · 新增链接有收益时，旧面损失够不够？

[思路与边界 · 早期手稿导读 · 分区、点对覆盖与联合补偿](../../HistoryCuts.zh.md) · [全部专题](../README.md)

本目录保留独立编译环境中的历史源码。请以实际声明的假设为准。下表只摘录部分声明名。

|Lean 文件|定位词|
|---|---|
|[Base.lean](Base.lean)|`Mass.nn` · `Mass.ub` · `cap`|
|[Block.lean](Block.lean)|`pay_all` · `vol_all` · `by_col`|
|[Cloth.lean](Cloth.lean)|`rigidity`|
|[Cover.lean](Cover.lean)|`finite_cover`|
|[Energy.lean](Energy.lean)|`scalar` · `energy` · `clean_bound`|
|[Exact.lean](Exact.lean)|`support`|
|[Flow.lean](Flow.lean)|`escape` · `join_none` · `hall`|
|[Pair.lean](Pair.lean)|`pair`|
|[Ratio.lean](Ratio.lean)|`tilt` · `scale` · `cubic`|
|[Shape.lean](Shape.lean)|`shape`|
|[Sharp.lean](Sharp.lean)|`exact_price` · `extreme` · `mixed_cost`|
|[Witness.lean](Witness.lean)|`counts` · `valid` · `polynomials`|

在仓库根目录运行 `python3 guide/replay.py cloth`。首次运行见[环境说明](../README.md)。
