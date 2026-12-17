import Std
namespace GlobalAudit
def p : Int := 12131078480536523811484838893296917069
def d : Int := 21761341827791045975175491057073268285
def t : Int := 6145060058718480382347043902
def S : Int := 10^35
def cap : Int := 10^28
theorem comparison : 9*p>5*d ∧ p<d ∧
    p*20112042219411162986460404475749798998414653657 <
    d*11211659864687285447795003362130922478452585365 ∧
    248*S>105*cap ∧
    4000*((9*p-5*d)*248*S-9*d*105*cap) ≥ 3*(627*S+105*cap)*9*d := by decide
-- Encode an unordered triple by the sum of three powers of two.
def edge (a b c : Nat) := 2^a+2^b+2^c
def triples (v : Array Nat) : Array Nat := Id.run do
  let mut x := #[]
  for i in [:v.size] do
    for j in [i+1:v.size] do
      for k in [j+1:v.size] do
        x := x.push (edge v[i]! v[j]! v[k]!)
  return x
def indexOf (e : Array Nat) : Array Nat := Id.run do
  let mut r := Array.replicate 128 99
  for i in [:e.size] do r := r.set! e[i]! i
  return r
def select (m : Nat) (v : Array Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:v.size] do
    if m.testBit v[i]! then x := x+2^i
  return x
def canon : Array Nat := Id.run do
  let inv := indexOf (triples #[0,1,2,3,4])
  let mut ans := (Array.range 1024)
  for a in [1:5] do
    for b in [1:5] do
      for c in [1:5] do
        if a == b || b == c || a == c then continue
        let v := (triples #[0,a,b,c,10-a-b-c]).map fun x => inv[x]!
        for m in [:1024] do
          ans := ans.set! m (min ans[m]! (select m v))
  return ans
def edges7 : Array Nat := Id.run do
  let mut x := #[]
  for k in [:7] do
    for i in [:k] do
      for j in [i+1:k] do x := x.push (edge i j k)
  return x
def events : Array (Nat × Array Nat) := Id.run do
  let inv := indexOf edges7
  let mut ans := #[]
  for r in [:7] do
    for i in [:7] do
      for j in [i+1:7] do
        if i == r || j == r then continue
        let v := #[r] ++ ((Array.range 7).filter fun x => x != i && x != j && x != r)
        ans := ans.push (inv[edge i j r]!, (triples v).map fun x => inv[x]!)
  return ans
end GlobalAudit

open GlobalAudit
def main : IO Unit := do
  let mut W : Array Int := Array.replicate 1024 0
  let f ← IO.FS.Handle.mk "weights.txt" .read
  for _ in [:63] do
    let [a,b] := (← f.getLine).trim.splitOn " " | throw (IO.userError "weight")
    let some k := a.toNat? | throw (IO.userError "key")
    let some w := b.toInt? | throw (IO.userError "value")
    unless -cap ≤ w ∧ w ≤ cap do throw (IO.userError "cap")
    W := W.set! k w
  let wt := canon.map fun x => W[x]!
  unless events.size == 105 do throw (IO.userError "events")
  let input ← IO.FS.Handle.mk "../prior/prior/joint.tsv" .read
  let mut hit := 0
  for _ in [:3089] do
    let [i,s,y,z] := (← input.getLine).trim.splitOn " " | throw (IO.userError "row")
    let some m := s.toNat? | throw (IO.userError "mask")
    let some l := y.toInt? | throw (IO.userError "lo")
    let some h := z.toInt? | throw (IO.userError "hi")
    let k := ((Array.range 35).filter fun j => m.testBit j).size
    let mut a := 557460049*h-10^9*l+t*k
    let mut b := 10^9*(h-l)+35*t
    for (j,v) in events do
      let w := wt[select m v]!
      b := b+w
      if m.testBit j then a := a+w
    unless 0 < b ∧ a*d ≤ b*p do throw (IO.userError s!"failed {i}")
    if a*d == b*p then
      unless i == "499189" do throw (IO.userError "tight")
      hit := hit+1
  unless hit == 1 && (← input.getLine).isEmpty do throw (IO.userError "size")
  IO.println "Lean global audit passed, 3089 rows, 105 events, tight 499189"
