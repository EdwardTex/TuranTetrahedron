import Std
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
  let #[cap] ← readLine f | throw (IO.userError "cap")
  let six ← readMap f
  let vec ← readMap f
  let rows ← IO.FS.Handle.mk "tight.txt" .read
  let mut top := -1000000000*scale*scale
  for _ in [:5075] do
    let line ← readLine rows
    unless line.size == 9 do throw (IO.userError "size")
    let g := line[0]!.toNat
    let mut val : Int := ((Array.range 56).filter (fun i => g.testBit i)).size * scale * scale
    for (i,j,indices,pos) in pairs do
      let mut h := 0
      for k in [:20] do
        if g.testBit indices[k]! then h := h+2^k
      let some data := six[h]? | throw (IO.userError "projection")
      let id := data[0]!.toNat*4096
      val := val + 2*data[1]!
      for k in [:6] do
        let factor : Int := if g.testBit pos[k]! then 443 else -557
        val := val + 56*(scale/1000)*data[k+2]!*factor
      let a := vec.getD (id+line[i+1]!.toNat) #[]
      let b := vec.getD (id+line[j+1]!.toNat) #[]
      val := val+112*dot a b
    top := max top val
  unless top == cap && (← rows.getLine).trim == "" do throw (IO.userError "maximum")
  IO.println s!"5075 rows. Exact numerator {top} over {56*scale*scale}."
end Sheet
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "file")
  Sheet.state (← IO.FS.Handle.mk file .read)
