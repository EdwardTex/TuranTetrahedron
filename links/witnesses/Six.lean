import Std

def s : Int := 10^12
def triples (v : Array Nat) : Array Nat := Id.run do
  let mut a := #[]
  for k in [:v.size] do
    for j in [k+1:v.size] do
      for i in [j+1:v.size] do a := a.push (2^v[k]! + 2^v[j]! + 2^v[i]!)
  return a

def edges : Array Nat := Id.run do
  let mut a := #[]
  for k in [:6] do
    for i in [:k] do
      for j in [i+1:k] do a := a.push (2^i+2^j+2^k)
  return a

def refs : Array Nat := Id.run do
  let mut out := Array.replicate 64 99
  for i in [:20] do out := out.set! edges[i]! i
  return out

def perms : Array (Array Nat) := Id.run do
  let mut a := #[#[]]
  for _ in [:6] do
    let mut b := #[]
    for p in a do
      for k in [:6] do
        if !(p.contains k) then b := b.push (p.push k)
    a := b
  return a.map fun p => edges.map fun x =>
    let y := ((Array.range 6).filter fun i => x.testBit i).foldl (fun t i => t+2^p[i]!) 0
    refs[y]!

def image (m : Nat) (perm : Array Nat) : Nat := Id.run do
  let mut y := 0
  for k in [:20] do
    if m.testBit perm[k]! then y := y+2^k
  return y

def obs : Array Nat := Id.run do
  let mut a := #[]
  for i in [:6] do
    for j in [i+1:6] do
      let t := triples ((Array.range 6).filter fun u => u != i && u != j)
      a := a.push (t.foldl (fun x e => x+2^refs[e]!) 0)
  return a

structure Block where
  idx : Array Nat
  size : Nat
  vals : Array Int
deriving Inhabited

def readInts (file : IO.FS.Handle) : IO (Array Int) := do
  let some v := ((← file.getLine).trim.splitOn " ").mapM String.toInt?
    | throw (IO.userError "invalid number")
  return v.toArray

def readBlocks (file : String) : IO (Array Block × Array Int) := do
  let k ← IO.FS.Handle.mk "../circuit/keys.txt" .read
  let f ← IO.FS.Handle.mk file .read
  unless (← readInts f) == #[s] do throw (IO.userError "scale")
  let lin ← readInts f
  unless lin.size == 8 && lin[0]! == 7 && lin.all (· ≥ 0) do
    throw (IO.userError "linear terms")
  let mut res := #[]
  for _ in [:9] do
    let keys ← readInts k
    let n := keys.size - 2
    let mut idx := Array.replicate 1024 n
    for i in [:n] do idx := idx.set! keys[i+2]!.toNat i
    let a ← readInts f
    unless a.size == 1+n*n do throw (IO.userError "factor length")
    let mut vals := #[]
    for i in [:n] do
      for j in [:n] do
        let mut x := 0
        for l in [:n] do
          let u := 1+l*n+i
          let v := 1+l*n+j
          x := x+a[u]!*a[v]!
        vals := vals.push x
    res := res.push ⟨idx,n,vals⟩
  return (res,lin)

def code (m : Nat) (v : Array Nat) : Nat :=
  (triples v).foldl (fun x e => 2*x + if m.testBit refs[e]! then 1 else 0) 0

def eventList (m : Nat) : Array (Nat × Nat × Nat × Int) := Id.run do
  let mut ev := #[]
  ev := ev.push (0, code m #[0,1,2], code m #[3,4,5], 1)
  ev := ev.push (1, code m #[0,1,2], code m #[0,3,4], 9)
  let x := min (code m #[0,1,2,3]) (code m #[0,1,3,2])
  let y := min (code m #[0,1,4,5]) (code m #[0,1,5,4])
  ev := ev.push (2,x,y,9)
  ev := ev.push (3+code m #[0,1,2], code m #[0,1,2,3], code m #[0,1,2,4], 36)
  let c := code m #[0,1,2,3]
  let k := #[0,1,3,7].idxOf c
  if k < 4 then ev := ev.push (5+k,code m #[0,1,2,3,4],code m #[0,1,2,3,5],36)
  return ev

def bits (m : Nat) := ((Array.range 20).filter fun i => m.testBit i).size
def verify (file : String) (mult price kappa : Int) : IO Unit := do
  let (bl,lin) ← readBlocks file
  let mut seen := ByteArray.emptyWithCapacity (2^20)
  for _ in [:2^20] do seen := seen.push 0
  let mut rows := 0
  let mut full := 0
  let mut valid := 0
  unless perms.size == 720 && obs.size == 15 do throw (IO.userError "permutation")
  for m in [:2^20] do
    if obs.any (fun u => m &&& u == u) then continue
    valid := valid+1
    if seen[m]! == 1 then continue
    rows := rows+1
    let n := bits m
    if n ≥ 14 then
      unless m == 261091 && n == 14 do throw (IO.userError "extremal")
      full := full+1
    let mut x := 0
    let mut y : Int := 0
    for p in perms do
      let u := image m p
      seen := seen.set! u 1
      if kappa == 0 then
        if bits (code u #[0,1,2,3,4]) == 7 then y := y+1
      else
        let witness := fun a => (code u #[a,0,1,2]) / 2 == 7
        if witness 3 then
          y := y+1
          if witness 4 && (code u #[3,4,0,1]) / 4 == 0 && code u #[3,4,2] == 0 then
            y := y-kappa
      let c := code u #[0,1,2,3]
      let k := 1 + 2 * bits (c / 2) + c % 2
      let e : Int := code u #[0,4,5]
      x := x + 3*s*lin[k]!*(9*e-5)
      for (k,l,r,w) in eventList u do
        let t := bl[k]!
        let i := t.idx[l]!
        let j := t.idx[r]!
        unless i < t.size && j < t.size do throw (IO.userError "index")
        x := x+w*t.vals[i*t.size+j]!
    unless s*s*(720*price-36000000*n + mult*y) ≥ 20000000*x do
      throw (IO.userError s!"bound at {m}")
  unless rows == 964 && full == 1 && valid == 477965 do throw (IO.userError "count")
  IO.println s!"Lean checked {file} on {rows} representatives, {valid} labelled graphs."

def main : IO Unit := do
  verify "seven.txt" 695956 325382 0
  verify "pairs.txt" 5051277 29675 3
  verify "ratio.txt" 2518925 380902 6
