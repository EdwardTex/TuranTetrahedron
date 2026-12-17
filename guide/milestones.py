"""Generate or check the exact historical ledger and its arithmetic-only Lean checks."""
import argparse
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent

def render():
    table = ["# 上界分数账本", "", "[逐步证明路线](Bounds.zh.md) · [研究导航](README.md) · [Lean 数值核验](Milestones.lean) · [原始分数表](milestones.tsv)", "",
             "按本项目留下的严格改进排列。小数向上取整至 12 位，降幅按精确分数之差近似显示。点击阶段名核对数字出处。历史证书的形式化程度不同，见路线图。", "",
             "|序号|阶段|上界向上取整|比前一行下降约|", "|---:|---|---:|---:|"]
    raw = ["", "## 精确分子与分母", "", "~~~text"]
    lean = ["import Std", "namespace Milestones", "-- Arithmetic only. The corresponding Turán proofs have different scopes."]
    prev = Fraction(1)
    for i, line in enumerate((HERE / "milestones.tsv").read_text().splitlines(), 1):
        name, fraction, source = line.split()
        val = Fraction(fraction)
        n, d = map(int, fraction.split('/'))
        evidence = (HERE / source).read_text()
        if str(n) not in evidence or str(d) not in evidence:
            raise ValueError(f"Check the original fraction for {name} in {source}")
        if not Fraction(5,9) < val < prev:
            raise ValueError(name)
        numerator = (n*10**12+d-1)//d
        gain = f"{float(prev-val):.6g}" if i > 1 else "—"
        table.append(f"|{i}|[{name}]({source})|0.{numerator:012d}|{gain}|")
        raw.append(f"{i:02d}  {name}  {fraction}")
        a,b = prev.as_integer_ratio()
        lean.extend([f"-- {name}", f"theorem step{i} : 5*{d} < 9*{n} ∧ {n}*{b} < {a}*{d} ∧",
                     f"    {numerator-1}*{d} < {n}*10^12 ∧ {n}*10^12 ≤ {numerator}*{d} := by decide +kernel",
                     f"#print axioms step{i}"])
        prev = val
    return {"Fractions.zh.md":"\n".join(table+raw+["~~~", "", "由 [milestones.py](milestones.py) 生成。Lean 只检查给定分数严格下降、均高于 $5/9$ 以及小数取整，不证明这些输入本身是图密度上界。", ""]),
            "Milestones.lean":"\n".join(lean+["end Milestones",""])}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    for file, text in render().items():
        path = HERE/file
        if args.write:
            path.write_text(text)
        elif path.read_text() != text:
            raise ValueError("Out of date: " + file)
    print("PASS: exact fractions, source numerals, order and rounding")
