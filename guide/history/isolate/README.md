# isolate · 主团以外的标记边如何处理？

[思路与边界 · 早期手稿导读 · 分区、点对覆盖与联合补偿](../../HistoryCuts.zh.md) · [全部专题](../README.md)

本目录保留独立编译环境中的历史源码。请以实际声明的假设为准。下表只摘录部分声明名。

|Lean 文件|定位词|
|---|---|
|[Conclusion.lean](Conclusion.lean)|`cycleOne` · `cycleTwo` · `Bands.constantBarrier`|
|[Cross.lean](Cross.lean)|`high` · `low` · `combine`|
|[Instances.lean](Instances.lean)|`free` · `symmetry`|
|[Isolate.lean](Isolate.lean)|`discriminant` · `reserve` · `tail`|
|[Mask.lean](Mask.lean)|`split` · `pairing` · `residue`|
|[Obstruction.lean](Obstruction.lean)|`free` · `symmetry` · `tally`|
|[Range.lean](Range.lean)|`tiny` · `chord` · `largeTwo`|
|[Rect.lean](Rect.lean)|`three` · `aggregate` · `downShort`|
|[Split.lean](Split.lean)|`cubeTangent` · `hole` · `wide`|

在仓库根目录运行 `python3 guide/replay.py isolate`。首次运行见[环境说明](../README.md)。
