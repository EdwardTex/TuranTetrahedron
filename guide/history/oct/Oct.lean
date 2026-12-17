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

def readBlocks : IO (Array Block) := do
  let k ← IO.FS.Handle.mk "keys.txt" .read
  let f ← IO.FS.Handle.mk "six.txt" .read
  for file in #[f] do
    unless (← readInts file) == #[s] && (← readInts file) == #[7,0,0,0,0,0,0,0] do
      throw (IO.userError "scale or linear terms")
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
  return res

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

def scale : Int := 36 * 420 * s * s

structure Extra where
  key : Nat
  labels : Array Int
  gram : Array Int
deriving Inhabited

def readData : IO (Int × Int × Array Nat × Array Extra) := do
  let f ← IO.FS.Handle.mk "more.txt" .read
  let #[a,b,c,d] ← readInts f | throw (IO.userError "header")
  unless b > 0 && d > 0 && a ≥ 0 && c ≥ 0 && 100 % b == 0 && 100 % d == 0 do
    throw (IO.userError "scale")
  let sel := (← readInts f).map Int.toNat
  let #[num] ← readInts f | throw (IO.userError "count")
  let mut arr := #[]
  for _ in [:num.toNat] do
    let row ← readInts f
    let co ← readInts f
    let n := row.size
    unless n*n == co.size do throw (IO.userError "dim")
    let labels := row.set! 0 (-1)
    for i in [1:n] do
      unless labels[i]! ≥ 0 && sel.contains (labels[i]!.toNat/100) do
        throw (IO.userError "unselected label")
    let mut gram := #[]
    for i in [:n] do
      for j in [:n] do
        let mut z : Int := 0
        for l in [:n] do z := z+co[n*l+i]!*co[n*l+j]!
        gram := gram.push z
    arr := arr.push (Extra.mk row[0]!.toNat labels gram)
  return (100*a/b,100*c/d,sel,arr)

def inner (v : Array Extra) (key : Nat) (x y : Int) : Int := Id.run do
  for block in v do
    if block.key == key then
      let n := block.labels.size
      let i := block.labels.idxOf x
      let j := block.labels.idxOf y
      if i < n && j < n then return block.gram[i*n+j]!
  return 0

def moreEdges : Array Nat := Id.run do
  let mut e := edges
  for i in [:6] do
    for j in [i+1:6] do e := e.push (64+2^i+2^j)
  return e

def projections : Array (Array Nat) := Id.run do
  let mut all := #[]
  for i in [:7] do
    all := all.push ((Array.range 35).filter fun a => !(moreEdges[a]!.testBit i))
  return all

def stat (m i : Nat) : Nat × Nat := Id.run do
  let mut ds : Array Nat := Array.replicate 6 0
  let mut d := 0
  for a in [:20] do
    if !(m.testBit a) then continue
    if edges[a]!.testBit i then
      d := d+1
    else
      for j in [:6] do
        if edges[a]!.testBit j then ds := ds.set! j (ds[j]!+1)
  let xs := ds.qsort (· > ·)
  let key := (((xs[0]!*10+xs[1]!)*10+xs[2]!)*10+xs[3]!)*10+xs[4]!
  return (key,d)

def checkSeven (sel : Array Nat) (v : Array Extra) (seen : Array Nat)
    (vals : Array Int) (upper penalty mode : Int) : IO Unit := do
  let mut count := 0
  let mut special := 0
  for m in sel do
    unless seen[m]! == m do throw (IO.userError "representative")
    let mut bad := #[]
    for i in [:20] do
      if m.testBit i then
        let mut f := 0
        for j in [:15] do
          let a := moreEdges[20+j]!-64
          if a &&& edges[i]! == a then f := f+2^j
        bad := bad.push f
    for u in [:32768] do
      if bad.any (fun b => u &&& b == b) then continue
      let h := m+u*2^20
      let g := projections.map (image h)
      let z := g.map (fun j => seen[j]!)
      let ids := (Array.range 7).filter fun r => sel.contains z[r]!
      let n := (z.filter (· == 261091)).size
      if ids.size < 2 && n == 0 then continue
      unless n ≤ 3 && z.all (· < 2^20) do throw (IO.userError "projection")
      count := count+1
      if n == 3 then special := special+1
      let mut val := z.foldl (fun x t => x+vals[t]!) 0
      if n == 3 then val := val - 7*(scale/100)*penalty
      if n == 2 && mode != 500 then
        let t := ((Array.range 35).filter fun i => h.testBit i).size
        if t == 23 then
          if mode == 100 || mode == 200 then val := val-7*(scale/300)*penalty
        else
          val := val+7*(scale/300)*penalty
          if mode == 400 && z.contains 65020 then val := val+14*(scale/300)*penalty
          if mode == 200 then
            val := val+7*(scale/300)*penalty
      for i in ids do
        for j in ids do
          if i ≥ j then continue
          let (k,a) := stat g[i]! (j-1)
          let (l,b) := stat g[j]! i
          unless k == l do throw (IO.userError "five roots")
          val := val+5040*inner v k (100*z[i]!+a) (100*z[j]!+b)
      unless val ≤ 7*upper do throw (IO.userError s!"seven at {h}")
  IO.println s!"Seven-position extensions checked {count}, with three copies {special}."

def main : IO Unit := do
  let bl ← readBlocks
  let (coef,penalty,sel,v) ← readData
  let f ← IO.FS.Handle.mk "target.txt" .read
  let #[limit,a,b] ← readInts f | throw (IO.userError "target")
  unless (coef == 0 || coef == 100 || coef == 200 || coef == 400 || coef == 500) && coef == a && penalty == b && sel.contains 261091 do throw (IO.userError "parameter")
  let upper := limit*(scale/1000000)
  let mut seen : Array Nat := Array.replicate (2^20) (2^20)
  let mut vals : Array Int := Array.replicate (2^20) 0
  let mut rows := 0
  let mut valid := 0
  let mut best := -100*scale
  let mut alt := -100*scale
  unless perms.size == 720 && obs.size == 15 do throw (IO.userError "permutation")
  for m in [:2^20] do
    if obs.any (fun r => m &&& r == r) then continue
    valid := valid+1
    if seen[m]! < 2^20 then continue
    rows := rows+1
    let mut x : Int := 0
    let mut copies := 0
    for p in perms do
      let u := image m p
      seen := seen.set! u m
      if (u ||| 73728) == 261091 then copies := copies+1
      for (k,l,r,w) in eventList u do
        let t := bl[k]!
        let i := t.idx[l]!
        let j := t.idx[r]!
        unless i < t.size && j < t.size do throw (IO.userError "index")
        x := x+w*t.vals[i*t.size+j]!
    let part : Int := if m == 261091 then -3 else if m == 56828 || m == 129726 then 1 else 0
    unless copies == (if part == -3 then 24 else if part == 1 then 8 else 0) do
      throw (IO.userError s!"candidate {m} {copies}")
    let mut y := 0
    for i in [:6] do
      let (k,t) := stat m i
      y := y+inner v k (-1) (-1)+2*inner v k (-1) (100*m+t)
    let q := (scale/20)*bits m+420*x+2520*y
    vals := vals.set! m q
    if !(sel.contains m) then best := max best q
    else if m != 261091 then alt := max alt q
  unless rows == 964 && valid == 477965 && best ≤ upper && 6*best+alt ≤ 7*upper do
    throw (IO.userError "regular six-point bound")
  IO.println s!"Six-position entries checked {rows}, labelled {valid}."
  checkSeven sel v seen vals upper penalty coef
