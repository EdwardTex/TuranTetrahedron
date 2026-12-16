"""Exact five-vertex graph certificate, checked without optimization software."""
import itertools as it
import json
from math import lcm
from pathlib import Path
import sys

base = Path(__file__).resolve().parent
z, top, low = json.loads((base/"proof.json").read_text())
assert all(a >= 0 and d > 0 for _,a,d,*_ in z+top+low)
assert [j for j,a,d in z] == [1,2,3]
for fs in (top,low):
    assert all(0<=i<=4 and len(v)==(6 if i==0 else 8) for i,a,d,*v in fs)
scale = lcm(200, *(d*20 for _,_,d in z), *(d for _,_,d,*_ in top+low))
pairs = [(i,j) for j in range(5) for i in range(j)]
def B(g,i,j):
    return (g>>pairs.index(tuple(sorted((i,j)))))&1

def row(g,upper):
    e = lambda i,j:B(g,i,j)
    def one(x,y):
        return e(0,x)+e(0,y)+3*e(x,y)
    def three(x):
        return e(0,x)+2*e(1,x)+4*e(2,x)
    r = g&7
    left,right = three(3),three(4)
    # Scale the two endpoints to the same integral unit.
    score = scale*(g&1)
    for j,a,d in z:
        if r==7 and left==(1<<j)-1:
            score+=a*(scale//(20*d))*((5 if upper else 4)-20*(right==7))
    for i,a,d,*v in top if upper else low:
        if i==0:
            t = v[one(1,2)] * v[one(3,4)]
        elif r==(0,0,1,3,7)[i]:
            t = v[left]*v[right]
        else:
            continue
        score+=a*(scale//d)*t
    return score

def orbit(g):
    for s in it.permutations(range(5)):
        yield sum(B(g,s[i],s[j])<<k for k,(i,j) in enumerate(pairs))

def main():
    print("unit",scale)
    covered=set()
    groups=[]
    scores = [(row(g,True),row(g,False)) for g in range(1023)]
    for g in range(1023):
        if g in covered:
            continue
        block = sorted(set(orbit(g)))
        assert g==min(block) and not covered.intersection(block)
        covered.update(block)
        groups.append(block)
        assert len(block)*list(orbit(g)).count(g)==120
        assert all(sum(scores[h][i] for h in block)*200<=len(block)*b*scale
                   for i,b in enumerate((150,143)))
    assert len(groups)==33 and covered==set(range(1023))
    print("PASS 1023 labelled graphs, 33 orbits, both endpoints")
    if len(sys.argv)>1:
        emit(Path(sys.argv[1]),groups)

def emit(path,groups):
    # Independent kernel evaluation of the endpoint inequalities on the exported orbits.
    with path.open("w") as f:
        def out(line):
            print(line,file=f)
        out("""set_option maxHeartbeats 20000000
set_option maxRecDepth 16000
namespace Five
def bit (g i : Nat) := (g / 2^i) % 2
def f (v : List Int) (a b : Nat) : Int := v.getD a 0 * v.getD b 0""")
        out(f"def unit : Int := {scale}")
        for name,fs,dlt in [('top',top,5),('low',low,4)]:
            out(f"""def {name} (g : Nat) : Int :=
  let r := g % 8
  let a := bit g 0 + bit g 1 + 3 * bit g 2
  let b := bit g 3 + bit g 6 + 3 * bit g 9
  let x := (g / 8) % 8
  let y := (g / 64) % 8
  unit * (bit g 0 : Int)""")
            for j,h,d in z:
                out(f"  + (if r = 7 ∧ x = {(1<<j)-1} then {h*(scale//(20*d))} * ({dlt} - (if y = 7 then 20 else 0)) else 0)")
            for i,h,d,*v in fs:
                if i==0:
                    out(f"  + {h*(scale//d)} * f {v} a b")
                else:
                    out(f"  + (if r = {(0,0,1,3,7)[i]} then {h*(scale//d)} * f {v} x y else 0)")
        out("""def ok (s : List Nat) : Bool :=
  decide (200 * (s.map top).sum ≤ 150 * (s.length : Int) * unit) &&
  decide (200 * (s.map low).sum ≤ 143 * (s.length : Int) * unit)""")
        for i,block in enumerate(groups):
            out(f"def orbit{i} : List Nat := {block}")
            out(f"theorem check{i} : ok orbit{i} = true := by decide +kernel")
        out("theorem checked : ["+', '.join('ok orbit'+str(i) for i in range(len(groups)))+"].all id = true := by")
        out("  simp only ["+', '.join('check'+str(i) for i in range(len(groups)))+"]")
        out("  rfl\n#print axioms checked\nend Five")

if __name__=="__main__":
    main()
