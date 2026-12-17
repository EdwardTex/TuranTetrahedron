# 历史 Lean 源码索引

[研究导航](../README.md) · [主仓库索引](../Files.zh.md) · [重放程序](../replay.py) · [编译记录](replay.log)

共 87 组，272 个文件，按导读中首次出现的专题分组。保留各组独立导入所需的同名文件。文件数包含重复模块，不代表独立结果数。历史目录与主目录同名时，例如 `hinge`，数学问题也可能不同。

## 重放范围

使用仓库固定的 Lean 4.19 与 [Mathlib 依赖](../../fusion/formal/lakefile.toml)。在根目录执行，首次下载依赖需要网络。

~~~bash
(cd fusion/formal && lake exe cache get)
python3 guide/replay.py --jobs 2
python3 guide/replay.py support sheet
~~~

每组在独立临时目录编译，含有限核算的文件可能较慢。程序检查 Lean 退出状态和常见的占位证明警告。它不调用源码中的 IO 主程序，不重建外部数据，也不把局部引理升级为整篇论文的证明。部分阶段仅保留数值日志摘录和 Lean 片段。完整可复算的当前一般证书请用 [Cove](../../cove/README.zh.md)。

## [早期构造、反例搜索与受限模型](../HistoryModels.zh.md)

- 从局部高密度到顶点覆盖　[seed](seed/README.md) · [atlas16](atlas16/README.md) · [seam](seam/README.md)
- 分裂顶点能增加多少密度　[general](general/README.md) · [metric16](metric16/README.md)
- 已知旧区的形状，加入新点会怎样　[block](block/README.md) · [stair](stair/README.md) · [surplus](surplus/README.md) · [pivot](pivot/README.md) · [ordered](ordered/README.md) · [cycle](cycle/README.md)
- 定向模型的范围和反例　[two](two/README.md) · [local](local/README.md) · [tilt](tilt/README.md) · [robust](robust/README.md) · [beyond](beyond/README.md) · [finite](finite/README.md) · [orbit](orbit/README.md) · [cubes](cubes/README.md)
- 不用逐面定向覆盖还能做什么　[transfer](transfer/README.md) · [interlock](interlock/README.md) · [shell](shell/README.md)

## [早期手稿导读 · 分区、点对覆盖与联合补偿](../HistoryCuts.zh.md)

- 覆盖每张面至少要花多少？　[shadow](shadow/README.md) · [sharpcover](sharpcover/README.md) · [rowlimit](rowlimit/README.md) · [beacon](beacon/README.md) · [crossprice](crossprice/README.md)
- 能否把上界化为消去两类面？　[degree](degree/README.md) · [vector](vector/README.md) · [tariff](tariff/README.md) · [exacteight](exacteight/README.md) · [pools](pools/README.md) · [reserve](reserve/README.md) · [gate](gate/README.md)
- 只规定同色点对能往哪里延伸，够不够？　[global](global/README.md) · [whole](whole/README.md) · [mixed](mixed/README.md) · [canopy](canopy/README.md) · [overlap](overlap/README.md) · [unsort](unsort/README.md)
- 主团以外的标记边如何处理？　[transport](transport/README.md) · [isolate](isolate/README.md) · [hinge](hinge/README.md) · [ladder](ladder/README.md) · [relay](relay/README.md)
- 跨色方向与共同见证能支付哪些误差？　[ferrers](ferrers/README.md) · [prism](prism/README.md) · [splitpay](splitpay/README.md) · [commonloss](commonloss/README.md)
- 极值性究竟能提供什么？　[strata16](strata16/README.md) · [joint16](joint16/README.md)
- 新增链接有收益时，旧面损失够不够？　[sharpcolor](sharpcolor/README.md) · [unequal](unequal/README.md) · [cloth](cloth/README.md) · [lace](lace/README.md) · [shuttle](shuttle/README.md) · [bridge](bridge/README.md)

## [早期手稿导读 · 枚举、识别与谱](../HistoryStructure.zh.md)

- 七点诱导清单怎样缩小　[oriented](oriented/README.md) · [sharp7](sharp7/README.md) · [chain](chain/README.md) · [lift4](lift4/README.md) · [release53](release53/README.md) · [curve](curve/README.md)
- 从共同的小图出发，能恢复多少大图结构　[crown](crown/README.md) · [oct](oct/README.md) · [spectra](spectra/README.md)
- 从移重损失到极限模型　[contact](contact/README.md) · [eigen](eigen/README.md) · [jewel](jewel/README.md) · [palette](palette/README.md)
- 定向和局部最优为何仍可能不够　[trace](trace/README.md) · [exchange](exchange/README.md)

## [最小加权反例、平衡滑窗和五点移重](../Balance.zh.md)

- 每种排序都有平衡窗口　[swivel](swivel/README.md)

## [一般上界是怎样逐步降下来的](../Bounds.zh.md)

- 从筛选实验到重新拟合　[global-refit](global-refit/README.md)
- 从七点面数到八点相容性　[global-center](global-center/README.md) · [support](support/README.md) · [sharp7-global](sharp7-global/README.md) · [sheet](sheet/README.md) · [global-flags](global-flags/README.md)
- 回到七点，重新求因子　[nexus](nexus/README.md) · [nexus-formal](nexus-formal/README.md) · [nimbus](nimbus/README.md) · [nimbus-formal](nimbus-formal/README.md) · [orbitx](orbitx/README.md) · [orbitx-formal](orbitx-formal/README.md)
- 同期覆盖支线　[global-sharp](global-sharp/README.md) · [compensation](compensation/README.md)
