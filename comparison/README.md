# How the upper bounds are ranked · 上界排名说明

[English ranking](../README.md) · [中文排名](../README.zh.md) · [Lean arithmetic](Order.lean)

The table covers selected public proofs and certificates for the ordinary density of the tetrahedron, one entry per team. It compares the numbers in the sources. The scope of formal verification varies across entries. A separate note records a private communication cited in [Table 2](https://arxiv.org/pdf/2610.33850#page=4) and [reference 30](https://arxiv.org/pdf/2610.33850#page=15). The uniform density, codegree variants, FDF restrictions and lower bounds address different questions.

本表只比较普通三均匀超图的四面体 Turán 密度上界。每组作者列一条公开论文或证书。排名仅覆盖列出的来源，不能保证穷尽所有预印本、新发布的仓库和未发表结果。数值大小和形式化程度是两项不同的指标。私人通信列在表下。外部证明请查阅各行原文。

## Reproduce and update · 复算和更新

From the repository root with Python 3.11+, GNU coreutils and Lean 4.19.0 on PATH, run

```bash
python3 comparison/update.py
```

This checks the published local manifests, compares fractions, verifies the order and upward rounding in Lean, and reports stale tables. Lean checks only the numerical comparison of the cited inputs.

For a new seven-position release, first replay its integer certificate and Lean files in a new sibling directory using the [Tide layout](../tide/README.md). Store `replay.log`, `formal.log`, `formal/Transfer.lean`, bilingual notes and `SHA256SUMS` with the certificate. The generator selects the smallest exact bound among matching releases. When the external references change, review the source values and date in [update.py](update.py). Run

```bash
python3 comparison/update.py --write
python3 comparison/update.py
```

Publish both READMEs and `comparison/Order.lean` together with each stronger certificate. Other certificate formats need their own reader. The script does not access GitHub or run a background literature search.

每次新证书通过复算后，运行上面两条命令，即可在中英文首页重新排序、高亮本组、更新证明链接并生成数字比较证明。新证书和榜单一起发布。外部文献需另行检索，日期记录文献核对时间。脚本不会自动发布未经核对的搜索结果。

## Earlier releases by this group · 本组公开历史

Anxin Tian and Huiwen Yang, HKUST

|Date|Upper bound|Proof and verification|
|---|---:|---|
|2026-12-16|0.557248268844|[Seven-position refit](../cove/README.md)|
|2026-12-16|0.557260764050|[Seven positions and degree deviation](../brook/README.md)|
|2026-12-16|0.557263479491|[Refitted seven-position certificate](../tide/README.md)|
|2026-12-16|0.557273690317|[Seven positions](../sail/README.md)|
|2026-12-15|0.557459921942|[Joint certificate](../fusion/README.md)|
|2026-12-14|0.557463655395|[Affine certificate](../affine/README.md)|
