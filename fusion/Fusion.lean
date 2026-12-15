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
def loadSeven : IO (Array (Int × Int)) := do
  let mut values := #[]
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
  let input ← IO.FS.Handle.mk "joint.tsv" .read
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
    values := values.push (a,b)
    if a*d == b*p then
      unless i == "8344" do throw (IO.userError "tight")
      hit := hit+1
  unless hit == 1 && (← input.getLine).isEmpty do throw (IO.userError "size")
  IO.println "Lean global audit passed, 3089 rows, 105 events and 21 square blocks, tight 8344"

  return values
open Std
namespace Sheet

def readLine (f : IO.FS.Handle) : IO (Array Int) := do
  let some v := ((← f.getLine).trim.splitOn " ").mapM String.toInt?
    | throw (IO.userError "bad row")
  return v.toArray

def edges (n : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for k in [:n] do
    for i in [:k] do
      for j in [i+1:k] do
        a := a.push (2^i + 2^j + 2^k)
  return a

def scale : Int := 10^11

def dot (a b : Array Int) : Int := Id.run do
  let mut s := 0
  for i in [:min a.size b.size] do s := s + a[i]!*b[i]!
  return s

def pairs : Array (Nat × Nat × Array Nat × Array Nat) := Id.run do
  let e := edges 8
  let mut data := #[]
  for i in [:8] do
    for j in [i+1:8] do
      let k := 2^i + 2^j
      let sel := (Array.range 56).filter fun u => (e[u]! &&& k) == 0
      let mut pos := #[]
      for l in [:8] do
        if i != l && j != l then pos := pos.push (e.idxOf (k+2^l))
      data := data.push (i,j,sel,pos)
  return data

def readMap (f : IO.FS.Handle) : IO (HashMap Nat (Array Int)) := do
  let #[n] ← readLine f | throw (IO.userError "missing size")
  let mut tab := (∅ : HashMap Nat (Array Int))
  for _ in [:n.toNat] do
    let line ← readLine f
    tab := tab.insert line[0]!.toNat (line.extract 1 line.size)
  return tab

def state (f : IO.FS.Handle) : IO Unit := do
  let seven ← loadSeven
  let #[num,den] ← readLine f | throw (IO.userError "cap")
  let six ← readMap f
  let vec ← readMap f
  let rows ← IO.FS.Handle.mk "tight.txt" .read
  let mut ties := 0
  let mut bad := 0
  for _ in [:5075] do
    let line ← readLine rows
    unless line.size == 9 do throw (IO.userError "size")
    let g := line[0]!.toNat
    let mut val : Int := 0
    let mut slope : Int := 0
    let mut a7 : Int := 0
    let mut b7 : Int := 0
    for i in [1:9] do
      unless line[i]! ≥ 0 && line[i]! < 3089 do throw (IO.userError "index")
      let (x,y) := seven[line[i]!.toNat]!
      a7 := a7+x
      b7 := b7+y
    for (i,j,indices,pos) in pairs do
      let mut h := 0
      for k in [:20] do
        if g.testBit indices[k]! then h := h+2^k
      let some data := six[h]? | throw (IO.userError "projection")
      let id := data[0]!.toNat*4096
      val := val + 2*data[1]!
      for k in [:6] do
        let term := 56*scale*data[k+2]!
        unless term ≥ 0 do throw (IO.userError "negative coefficient")
        if g.testBit pos[k]! then val := val+term
        slope := slope+term
      let a := vec.getD (id+line[i+1]!.toNat) #[]
      let b := vec.getD (id+line[j+1]!.toNat) #[]
      val := val+112*dot a b
    let a8 := 56000*scale*scale*a7+471*S*val
    let b8 := 56000*scale*scale*b7+471*S*slope
    unless b8 > 0 && a8*den ≤ b8*num do throw (IO.userError "claim")
    if a8*den == b8*num then ties := ties+1
    if 9*a8 > 5*b8 then bad := bad+1
  unless ties > 0 && den > 0 && (← rows.getLine).trim == "" do throw (IO.userError "maximum")
  IO.println s!"5075 verified, ties {ties}, above 5/9 {bad}, optimum {num} / {den}."
end Sheet
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "file")
  Sheet.state (← IO.FS.Handle.mk file .read)
