"""Render both rankings from exact values, then check the arithmetic with Lean 4."""
from pathlib import Path
from fractions import Fraction as F
import re, subprocess, sys, tempfile
repo=Path(__file__).resolve().parent.parent
reviewed="2026-12-16"
sources=[
("Brian Daley", "624362834107994791/1120000000000000000", "https://github.com/brian-egra/turan-tetrahedron-0557467", "Rational certificate", "有理数证书"),
("Bernard Lidický, Jan Volec", "0.557522", "https://arxiv.org/pdf/2610.33850#page=4","Table 2, upper bound","表 2 上界列"),
("Gyeongwon Jeong, Seonghun Park, Seonghyuk Im, Joonkyung Lee, Hongseok Yang","14993367693127837/26880000000000000","https://arxiv.org/pdf/2609.27495v2","Theorem 1.1 · Lean 4","定理 1.1 · Lean 4"),
("Bitter Lemma","20054517378992245091492407382410453836758476912590554739146183/35718216720083656143761911823791703094876945018768310546875000","https://github.com/bitterlemma/erdos-500","Exact threshold","精确阈值"),
("Rahil Baber","0.5615","https://arxiv.org/pdf/1201.3587#page=14","Section 5.1","第 5.1 节")]
def local():
    for file in sorted(repo.glob("*/replay.log")):
        p=file.parent
        if not (p/"formal/Transfer.lean").is_file():continue
        s=file.read_text()
        r=re.search(r"^exact upper bound (\d+/\d+) decimal [0-9.]+ witness (\d+)$",s,re.M)
        if not r:continue
        value=F(r[1])
        if not (F(5,9)<value<1):raise ValueError(value)
        if "PASS 1295600 at both endpoints" not in s or f"Lean replay passed for all 1295600 rows with equality at {r[2]}" not in s:
            raise ValueError(file)
        audit=(p/"formal.log").read_text()
        if ".tetrahedron_of_rows' depends on axioms" not in audit or any(k in audit for k in ["sorryAx","error:","admit"]):
            raise ValueError(audit)
        if f"def U : ℝ := {value.numerator} / {value.denominator}" not in (p/"formal/Transfer.lean").read_text():
            raise ValueError(p)
        for f in ["README.md","README.zh.md","SHA256SUMS"]:
            if not (p/f).is_file():raise FileNotFoundError(p/f)
        subprocess.run(["sha256sum","--quiet","-c","SHA256SUMS"],check=True,cwd=p)
        yield value,p.name
def ceil12(v):
    return -((-10**12*v.numerator)//v.denominator)
def show(v):
    return ("0.%012d"%ceil12(v)).rstrip("0")
value,folder=min(local())
rows=[(F(v),name,link,en,cn) for name,v,link,en,cn in sources]
report=repo/folder/"theorem.log"
finish=repo/folder/"formal/Finish.lean"
verified=False
if report.exists() and finish.exists():
    raw=report.read_text()
    verified=("'Tide.tetrahedronDensity_le' depends on axioms:" in raw and
              "theorem tetrahedronDensity_le : tetrahedronDensity ≤ U" in finish.read_text() and
              not any(t in raw for t in ["error:", "sorryAx", "admit"]))
proof=("Certificate · Lean 4","整数证书 · Lean 4") if verified else ("Certificate · conditional Lean proof","整数证书 · Lean 条件证明")
rows.append((value,"Anxin Tian, Huiwen Yang (HKUST)",None,*proof))
rows.sort()
def render(zh):
    title="普通 Turán 四面体密度 · 国际公开上界排名" if zh else "Turán tetrahedron density · International comparison of public upper bounds"
    explanation=("按所列论文或公开证书的数值从小到大排列，每组作者列一项。分数向上取整至 12 位小数。仅比较普通密度，未穷尽全球结果。" if zh else
                 "Smaller is stronger. One entry per team, ordinary density only. Fractions are rounded up to 12 decimals. Coverage is limited to the public sources below.")
    table=["<!-- bounds:start -->","## "+title,"",reviewed+" · "+explanation,"",
           "|排名|上界|作者|证明与核验范围|" if zh else "|Rank|Upper bound|Authors|Proof and scope|",
           "|---:|---:|---|---|"]
    for i,(v,name,link,en,cn) in enumerate(rows,1):
        proof=link or (folder+("/README.zh.md" if zh else "/README.md"))
        cells=[str(i),show(v),name,"["+(cn if zh else en)+"]("+proof+")"]
        if link is None:cells=["**"+t+"**" for t in cells]
        table+=["| "+" | ".join(cells)+" |"]
    table+=["",("**另有报告值 0.55733。** Katsuki Fujisawa、Aldo Kiem、Sebastian Pokutta、Christoph Spiegel 的结果来自[表 2 和文献 30](https://arxiv.org/pdf/2610.33850#page=4)所列私人通信。未找到公开证明，单列供比较。本项目仍需补全 Lean 的目录与期望展开证明。[排名核对](comparison/README.md)" if zh else
        "**Also reported, 0.55733.** [Table 2 and reference 30](https://arxiv.org/pdf/2610.33850#page=4) cite a private communication by Katsuki Fujisawa, Aldo Kiem, Sebastian Pokutta and Christoph Spiegel. We list it separately because we found no public proof. This project still needs Lean proofs of catalogue coverage and the expectation expansion. [Ranking checks](comparison/README.md)"),"<!-- bounds:end -->"]
    return "\n".join(table)
def lean():
    out=["import Std","namespace BoundOrder","-- Arithmetic on the cited numbers. See the sources for the actual bounds."]
    prev=F(5,9)
    for i,(u,name,*_) in enumerate(rows,1):
        a,b=prev.as_integer_ratio()
        c,d=u.as_integer_ratio()
        q=ceil12(u)
        out += [f"-- {name}",f"theorem rank{i} : {a}*{d} < {c}*{b} ∧",
                f"    {q-1}*{d} < {c}*10^12 ∧ {c}*10^12 ≤ {q}*{d} := by decide +kernel",
                f"#print axioms rank{i}"]
        prev=u
    return "\n".join(out+["end BoundOrder",""])
outputs={repo/"comparison/Order.lean":lean()}
for zh in [True,False]:
    p=repo/("README.zh.md" if zh else "README.md")
    s=p.read_text()
    if "<!-- bounds:start -->" in s:
        s=s[:s.index("<!-- bounds:start -->")]+render(zh)+s[s.index("<!-- bounds:end -->")+len("<!-- bounds:end -->"):]
    else:
        a=s.index("\n## ")
        s=s[:a]+"\n"+render(zh)+"\n"+s[a:]
    outputs[p]=s
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"Order.lean"
    f.write_text(lean())
    subprocess.run(["lean",str(f)],cwd=repo,check=True)
for p,s in outputs.items():
    if sys.argv[1:]==["--write"]:p.write_text(s)
    elif not p.exists() or p.read_text()!=s:raise ValueError("Regenerate "+str(p))
print("OK",folder,value,show(value))
