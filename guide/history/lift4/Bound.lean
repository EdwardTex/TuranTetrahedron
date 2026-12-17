import Std
namespace GlobalAudit
def p : Int := 7878825259036592932862489919918995153
def d : Int := 14133435044685510899641010156715512190
def t : Int := 6145060058718480382347043902
def S : Int := 10^35
def cap : Int := 10^29
theorem comparison : 9*p>5*d ∧ p<d ∧
    p*21761341827791045975175491057073268285 <
    d*12131078480536523811484838893296917069 ∧
    248*S>105*cap ∧
    4000*((9*p-5*d)*248*S-9*d*(105*cap+10^32)) ≥ 3*(627*S+105*cap)*9*d := by decide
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
def pairs (v : Array Nat) : Array Nat := Id.run do
  let mut x := #[]
  for i in [:v.size] do
    for j in [i+1:v.size] do x := x.push (2^v[i]!+2^v[j]!)
  return x

def orders : Array (Array Nat × Array Nat) := Id.run do
  let inv := indexOf (triples (Array.range 5))
  let pinv := indexOf (pairs (Array.range 5))
  let mut ans := #[]
  for a in [:5] do
    for b in [:5] do
      for c in [:5] do
        for e in [:5] do
          if a == b || a == c || a == e || b == c || b == e || c == e then continue
          let v := #[a,b,c,e,10-a-b-c-e]
          ans := ans.push ((triples v).map fun x => inv[x]!, (pairs v).map fun x => pinv[x]!)
  return ans

def splits : Array (Array Nat × Array Nat × Array Nat) := Id.run do
  let inv := indexOf edges7
  let mut ans := #[]
  for i in [:7] do
    for j in [i+1:7] do
      let v := (Array.range 7).filter fun x => x != i && x != j
      let ext := fun (a : Nat) => (pairs v).map fun x => inv[x+2^a]!
      ans := ans.push ((triples v).map fun x => inv[x]!, ext i, ext j)
  return ans

def signatures (h u v : Nat) : Nat × Nat × Nat := Id.run do
  let mut key := 1024
  let mut x := 1024
  let mut y := 1024
  for (t,s) in orders do
    let val := select h t
    if val < key then
      key := val
      x := 1024
      y := 1024
    if val == key then
      x := min x (select u s)
      y := min y (select v s)
  return (key,x,y)

def readSq : IO (Array (Array (Int × Array Int))) := do
  let file ← IO.FS.Handle.mk "squares.txt" .read
  let mut sq := Array.replicate 1024 #[]
  let mut lim : Int := 0
  while true do
    let line ← file.getLine
    if line.isEmpty then break
    let some (key::w::coeff) := (line.trim.splitOn " ").mapM String.toInt?
      | throw (IO.userError "invalid square")
    let data := coeff.toArray
    unless key ≥ 0 && key < 1024 && w ≥ 0 && data.size % 2 == 0 do throw (IO.userError "square")
    let mut tab := Array.replicate 1024 (0:Int)
    let mut top : Int := 0
    for i in [:data.size/2] do
      let z := data[2*i+1]!
      let a := data[2*i]!
      unless 0 ≤ a && a < 1024 do throw (IO.userError "code")
      tab := tab.set! a.toNat z
      top := max top (z*z)
    lim := lim+w*top
    sq := sq.set! key.toNat (sq[key.toNat]!.push (w,tab))
  unless 21*lim ≤ 10^32 do throw (IO.userError "bound")
  return sq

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
  let squares ← readSq
  unless orders.size == 120 && splits.size == 21 do throw (IO.userError "split")
  let input ← IO.FS.Handle.mk "prior/prior/prior/prior/joint.tsv" .read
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
    for (r,x,y) in splits do
      let (c,u,v) := signatures (select m r) (select m x) (select m y)
      for (w,tab) in squares[c]! do a := a+w*tab[u]!*tab[v]!
    unless 0 < b ∧ a*d ≤ b*p do throw (IO.userError s!"failed {i}")
    if a*d == b*p then
      unless i == "8344" do throw (IO.userError "tight")
      hit := hit+1
  unless hit == 1 && (← input.getLine).isEmpty do throw (IO.userError "size")
  IO.println "Lean global audit passed, 3089 rows, 105 events and 21 square blocks, tight 8344"
