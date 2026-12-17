"""Build the source and historical indexes from the tracked research files."""
from collections import defaultdict
from pathlib import Path
import argparse
import re
import subprocess
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ARCHIVE = HERE / 'history'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--write', action='store_true')
args = parser.parse_args()


def output(file, lines):
    s = '\n'.join(lines) + '\n'
    if args.write:
        file.write_text(s)
    elif file.read_text() != s:
        raise ValueError(f'Index out of date: {file}')


def link(path):
    return f'[{path.name}]({quote(path.as_posix())})'


def names(file):
    # Show a few declaration names for navigation only.
    source = file.read_text()
    for pat in ['theorem|lemma', 'structure|inductive|def|abbrev']:
        found = re.findall(r'^(?:private |noncomputable |protected )*(?:' + pat + r')\s+([^\s(:{\[]+)', source, re.M)
        if found:
            return ' · '.join(f'`{s}`' for s in dict.fromkeys(found[:2]+found[-1:]) if '|' not in s)
    return '导入、示例或检查入口'


groups = sorted(p for p in ARCHIVE.iterdir() if p.is_dir() and list(p.glob('*.lean')))
sections = defaultdict(list)
assigned = set()
for name in ['HistoryModels', 'HistoryCuts', 'HistoryStructure', 'Balance', 'Bounds']:
    doc = HERE / (name + '.zh.md')
    topic = doc.read_text().splitlines()[0].lstrip('# ')
    for part in re.split(r'^## ', doc.read_text(), flags=re.M)[1:]:
        title = re.sub(r'^\d+\s*', '', part.splitlines()[0])
        for slug in re.findall(r'\(history/([\w-]+)/', part):
            directory = ARCHIVE / slug
            if directory not in groups or directory in assigned:
                continue
            assigned.add(directory)
            files = sorted(directory.glob('*.lean'))
            lines = ['# ' + slug + ' · ' + title, '',
                     f'[思路与边界 · {topic}](../../{doc.name}) · [全部专题](../README.md)', '',
                     '本目录保留独立编译环境中的历史源码。请以实际声明的假设为准。下表只摘录部分声明名。', '',
                     '|Lean 文件|定位词|','|---|---|']
            lines += [f'|{link(Path(p.name))}|{names(p)}|' for p in files]
            if (directory/'values.txt').exists():
                lines += ['', '[历史日志中的分数](values.txt) · [数值比较](../../Fractions.zh.md)']
            lines += ['', f'在仓库根目录运行 `python3 guide/replay.py {slug}`。首次运行见[环境说明](../README.md)。']
            output(directory / 'README.md', lines)
            sections[(topic, doc.name, title)].append(f'[{slug}]({slug}/README.md)')
if set(groups)-assigned:
    raise ValueError(sorted(p.name for p in set(groups)-assigned))
lines = ['# 历史 Lean 源码索引', '', '[研究导航](../README.md) · [主仓库索引](../Files.zh.md) · [重放程序](../replay.py) · [编译记录](replay.log)', '',
         f'共 {len(groups)} 组，{len(list(ARCHIVE.glob("*/*.lean")))} 个文件，按导读中首次出现的专题分组。保留各组独立导入所需的同名文件。文件数包含重复模块，不代表独立结果数。历史目录与主目录同名时，例如 `hinge`，数学问题也可能不同。', '',
         '## 重放范围', '', '使用仓库固定的 Lean 4.19 与 [Mathlib 依赖](../../fusion/formal/lakefile.toml)。在根目录执行，首次下载依赖需要网络。', '',
         '~~~bash', '(cd fusion/formal && lake exe cache get)', 'python3 guide/replay.py --jobs 2', 'python3 guide/replay.py support sheet', '~~~', '',
         '每组在独立临时目录编译，含有限核算的文件可能较慢。程序检查 Lean 退出状态和常见的占位证明警告。它不调用源码中的 IO 主程序，不重建外部数据，也不把局部引理升级为整篇论文的证明。部分阶段仅保留数值日志摘录和 Lean 片段。完整可复算的当前一般证书请用 [Cove](../../cove/README.zh.md)。']
prev = None
for (topic, doc, title), items in sections.items():
    if topic != prev:
        lines += ['', f'## [{topic}](../{doc})', '']
        prev = topic
    lines += [f'- {title}　' + ' · '.join(items)]
output(ARCHIVE / 'README.md', lines)

paths = defaultdict(list)
files = subprocess.check_output(['git','ls-files','-z','*.lean','*.md'], cwd=ROOT).decode().split('\0')
for file in files:
    if file and not file.startswith('guide/'):
        paths[Path(file).parent].append(Path('..') / file)
lines = ['# 主仓库报告与 Lean 文件索引', '', '[研究导航](README.md) · [历史 Lean 索引](history/README.md) · [阶段数值核验](Milestones.lean)', '',
         '按目录列出 `guide/` 之外的已跟踪 Markdown 和 Lean 文件，包含上游说明和批量计算模块。报告在前，Lean 源码在后。核验脚本和数据请从对应目录进入。']
for path, items in sorted(paths.items()):
    label = str(path) if path.parts else '根目录'
    lines += ['', f'## [{label}]({quote((Path("..") / path).as_posix())}/)']
    for suffix in ('.md','.lean'):
        chosen = [link(p) for p in items if p.suffix==suffix]
        for i in range(0,len(chosen),10):
            lines += ['', ' · '.join(chosen[i:i+10])]
output(HERE/'Files.zh.md', lines)
print('PASS:', len(groups), 'archive groups,', sum(map(len,paths.values())), 'main project files')
