# Verification times · 核验耗时

2026-12-16 UTC. Linux x86-64, Intel Xeon Platinum 8480C, g++ 13.3.0, Python 3.12.3, NumPy 1.26.4, Lean 4.19.0 with a pinned Mathlib cache.

|Stage · 阶段|Wall seconds · 墙钟秒数|
|---|---:|
|Initial integer scan with a prebuilt catalogue · 已有目录的首次整数核验|57.838|
|[Fresh numerical replay](replay.log) · 重建目录和双端点复核|83.231|
|[Transfer](formal.log) · 分析归约|22.088|
|[General bound and degree deviation](theorem.log) · 一般上界及移重定理|1554.109|
|Included permutation sweep · 其中 112 组排列核验|1029.304|
|[Separate cyclic extension project](../braid/check.log) · 独立的三块扩张项目|233.661|

The session started at 05:28:41 UTC. The coefficients were frozen at 05:42:32. The full audit started at 05:43:33 using 24 catalogue jobs, 70 OpenMP threads and 112 permutation jobs. The numerical replay and formal audit ran in parallel on the same certificate. The formal audit used the previously generated integer table. The separate structural result is independent of this bound.

本轮从 UTC 05:28:41 开始，05:42:32 固定本证书的系数。05:43:33 开始正式核验，覆盖检查 24 路，OpenMP 70 线程，排列检查 112 路。数值重放与形式化核验同步执行，后者读取首次整数核验产生的表。表中时间有重叠。三块扩张不参与本次一般上界的证明。
