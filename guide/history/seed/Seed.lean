import Std

def s : Int := 10^12
theorem cross : (5*10^6-9*546443)*5*44 > (2*9*10^6 : Int) ∧
    (5*10^6-9*555152)*5*1000 > (2*9*10^6 : Int) := by decide

theorem lower (n f d : Int) (hd : 0 < d) (hq : 9*n ≥ 5*d)
    (hu : 10^6*n ≤ 546443*d + 400000*f) : 44*f > d := by omega

theorem extension (n f g d : Int) (hd : 0 < d) (hq : 9*n ≥ 5*d)
    (hu : 10^6*n + 25000*g ≤ 555152*d + 400000*f) : 2000*f > 125*g + 2*d := by omega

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
  vals : Array (Int × Int)
deriving Inhabited

def readInts (file : IO.FS.Handle) : IO (Array Int) := do
  let some v := ((← file.getLine).trim.splitOn " ").mapM String.toInt?
    | throw (IO.userError "invalid number")
  return v.toArray

def readBlocks : IO (Array Block) := do
  let k ← IO.FS.Handle.mk "keys.txt" .read
  let f ← IO.FS.Handle.mk "un4.txt" .read
  let g ← IO.FS.Handle.mk "ext16.txt" .read
  for file in #[f,g] do
    unless (← readInts file) == #[s] && (← readInts file) == #[7,0,0,0,0,0,0,0] do
      throw (IO.userError "scale or linear terms")
  let mut res := #[]
  for _ in [:9] do
    let keys ← readInts k
    let n := keys.size - 2
    let mut idx := Array.replicate 1024 n
    for i in [:n] do idx := idx.set! keys[i+2]!.toNat i
    let a ← readInts f
    let b ← readInts g
    unless a.size == 1+n*n && a.size == b.size do throw (IO.userError "factor length")
    let mut vals := #[]
    for i in [:n] do
      for j in [:n] do
        let mut x := 0
        let mut y := 0
        for l in [:n] do
          let u := 1+l*n+i
          let v := 1+l*n+j
          x := x+a[u]!*a[v]!
          y := y+b[u]!*b[v]!
        vals := vals.push (x,y)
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
def main : IO Unit := do
  let bl ← readBlocks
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
    let mut b := 0
    for i in [:6] do
      let q := bits (code m ((Array.range 6).filter (· != i)))
      if q > 7 then throw (IO.userError "five")
      if q == 7 then b := b+1
    let mut x : Int := 0
    let mut y : Int := 0
    for p in perms do
      let u := image m p
      seen := seen.set! u 1
      for (k,l,r,w) in eventList u do
        let t := bl[k]!
        let i := t.idx[l]!
        let j := t.idx[r]!
        unless i < t.size && j < t.size do throw (IO.userError "index")
        let (a,c) := t.vals[i*t.size+j]!
        x := x+w*a
        y := y+w*c
    let base : Int := 50000*n - if n == 14 then 400000 else 0
    unless 36*s*s*(546443-base) ≥ 10^6*x &&
      36*s*s*(555152-base) ≥ 10^6*y + 6*s*s*25000*b do
        throw (IO.userError s!"bound at {m}")
  unless rows == 964 && full == 1 && valid == 477965 do throw (IO.userError "count")
  IO.println s!"Lean verified both bounds on {rows} representatives, {valid} labelled graphs."

-- f, g, h, z are the numerators of the six-, five-, overlap-, and seven-position probabilities.
theorem seven (n f g h z d : Int)
    (ha : 10^6*n ≤ 546443*d + 400000*f)
    (hb : 10^6*n + 25000*g ≤ 555152*d + 400000*f)
    (hs : 225*h ≥ 30*f-g) (hz : z ≥ 7*h) :
    135000000*z ≥ 1407343*d + 35000000*(9*n-5*d) := by omega

theorem moreThan96 (n z d : Int) (hd : 0 < d)
    (hq : 9*n ≥ 5*d)
    (h : 135000000*z ≥ 1407343*d + 35000000*(9*n-5*d)) :
    96*z > d := by omega

theorem overlapSquare (a b : Int) : 30*a*b-b*b ≤ 225*a*a := by
  have u : 0 ≤ (15*a-b)*(15*a-b) := by
    by_cases h : 0 ≤ 15*a-b
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.mul_sub, Int.sub_mul] at u
  rw [Int.mul_comm b (15*a), Int.mul_assoc 15 a (15*a), ← Int.mul_assoc a 15 a,
    Int.mul_comm a 15] at u
  simp only [Int.mul_assoc] at u ⊢
  rw [← Int.mul_assoc 15 15 (a*a), show (15:Int)*15 = 225 by decide] at u
  omega
