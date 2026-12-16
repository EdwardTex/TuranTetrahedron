# Verification times · 核验耗时

2026-12-16 UTC. Linux x86-64, Intel Xeon Platinum 8480C, g++ 13.3.0, Python 3.12.3, NumPy 1.26.4, Lean 4.19.0 with the pinned mathlib cache.

|Stage · 阶段|Wall seconds · 墙钟秒数|
|---|---:|
|First integer scan with a prebuilt catalogue · 已有目录的首次整数核验|59.357|
|[Fresh numerical replay](replay.log) · 重建目录和双端点复核|84.052|
|[Transfer](formal.log) · 分析归约|23.199|
|[Full density theorem](theorem.log) · 完整一般上界|1411.632|
|Included permutation sweep · 其中 112 组排列核验|975.674|
|[Degree and reweighting proofs](strength.log) · 续跑 Finish 和移重各模块|65.182|

The research session began at 04:55:03 UTC. The selected coefficients were frozen at 05:00:36. The numerical replay used 70 OpenMP threads. The full check started at 05:02:13, with 24 coverage jobs, 80 OpenMP threads and 112 permutation jobs. A first invocation lacked the catalogue source in a scratch directory. It was corrected before the logged full run. After the upper bound passed, an edit to the running shell script caused a shell parse error. The original log retains that diagnostic. We checked the corrected script with bash -n and reran its final block, including Finish and all reweighting modules, using the saved compiled dependencies. Both theorems passed in that run. The release script runs these stages consecutively. Some stages overlapped in the recorded run.

本轮从 UTC 04:55:03 开始，05:00:36 固定本证书的系数。数值复核用 70 线程。首次调用时临时目录缺少目录生成器源文件，补齐后于 05:02:13 开始记录完整核验，覆盖检查 24 路，OpenMP 80 线程，排列分 112 组并发。一般上界通过后，运行中的脚本因中途编辑出现 shell 解析错误，原始日志保留了这条记录。修订后的脚本通过 bash -n 检查。复用本次保存的已编译依赖，从 Finish 开始完整重跑脚本最后一段，两项定理均通过，见 strength.log。发布脚本顺序执行，实测过程有并行，表中各项不能直接相加。
