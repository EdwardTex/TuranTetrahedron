# crossprice · 覆盖每张面至少要花多少？

[思路与边界 · 早期手稿导读 · 分区、点对覆盖与联合补偿](../../HistoryCuts.zh.md) · [全部专题](../README.md)

本目录保留独立编译环境中的历史源码。请以实际声明的假设为准。下表只摘录部分声明名。

|Lean 文件|定位词|
|---|---|
|[Balance.lean](Balance.lean)|`allowance` · `price` · `aggregate`|
|[Beacon.lean](Beacon.lean)|`endpoints` · `rankDemand` · `threshold`|
|[CrossPrice.lean](CrossPrice.lean)|`row` · `edgeLoss` · `stability`|
|[Four.lean](Four.lean)|`four` · `three`|
|[Fractional.lean](Fractional.lean)|`mono` · `nonneg` · `fraction`|
|[Ranks.lean](Ranks.lean)|`check0000` · `check0001` · `check0123`|
|[Shared.lean](Shared.lean)|`zero` · `one`|
|[Sharp.lean](Sharp.lean)|`translate` · `step` · `absorb`|

在仓库根目录运行 `python3 guide/replay.py crossprice`。首次运行见[环境说明](../README.md)。
