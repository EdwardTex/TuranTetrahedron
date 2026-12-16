import Std

namespace Rank
abbrev Vec := Array Int
def d := List.range 5
def ternary : List Int := [1,0,-1]
def signedRows : List Vec := ternary.flatMap fun a => ternary.flatMap fun b =>
  ternary.flatMap fun c => ternary.flatMap fun e => ternary.filterMap fun f =>
    let r := [a,b,c,e,f]
    if (r.dropWhile (· == 0)).head? == some 1 && r.contains (-1) then some r.toArray else none
def canonical := signedRows.filter fun r =>
  (r.toList.filter (· == 1)).length ≤ (r.toList.filter (· == -1)).length &&
    r.toList == ((r.toList.filter (· == 1)) ++ (r.toList.filter (· == -1)) ++ (r.toList.filter (· == 0)))
def minor (a b c e : Vec) (i j k l : Nat) :=
  let p := fun x y => a[x]! * b[y]! - a[y]! * b[x]!
  let q := fun x y => c[x]! * e[y]! - c[y]! * e[x]!
  p i j * q k l - p i k * q j l + p i l * q j k +
  p j k * q i l - p j l * q i k + p k l * q i j
def ray (a b c e : Vec) : Option (List Nat) := do
  let f := minor a b c e
  let x := f 1 2 3 4
  guard (x != 0)
  let u := [x,-f 0 2 3 4,f 0 1 3 4,-f 0 1 2 4,f 0 1 2 3]
  guard (u.all fun t => x*t > 0)
  let p := u.map Int.natAbs
  let g := p.foldl Nat.gcd 0
  return (p.map (· / g)).mergeSort
def rays : List (List Nat) := Id.run do
  let rows := signedRows.toArray
  let mut keep : Std.HashSet (List Nat) := {}
  for a in canonical do
    for i in [:rows.size] do
      for j in [:i] do
        for k in [:j] do
          if let some p := ray a rows[i]! rows[j]! rows[k]! then keep := keep.insert p
  return keep.toList.mergeSort

abbrev Problem := Array Nat × Nat
def cases (u : List (List Nat)) : List Problem := u.flatMap fun p =>
  let sq := p.sum ^ 2
  (List.range (sq+1)).filterMap fun val =>
    if 5*sq < 9*val && 394408885067163152*val ≤ 219783668420166481*sq then
      some (p.toArray,val) else none

def id3 (i j k : Nat) := 25*i+5*j+k
def blocks : List (List Nat) :=
  d.flatMap fun i => d.flatMap fun j => d.flatMap fun k => d.map fun l =>
    [id3 i j k,id3 i j l,id3 i k l,id3 j k l].eraseDups
abbrev Term := Nat × Bool × Nat
abbrev Row := List Term × Nat
def equations (p : Array Nat) (L : Nat) : List Row :=
  let n := p.toList.sum
  (d.flatMap fun i => d.flatMap fun j => if i < j then
    [(d.flatMap (fun k => [(id3 i j k,true,p[k]!),(id3 j i k,false,p[k]!)]),n),
     (d.flatMap (fun k => [(id3 k i j,true,p[k]!),(id3 k j i,false,p[k]!)]),n)]
    else []) ++
  (d.flatMap fun i => [fun j k => id3 i j k,fun j k => id3 j i k,fun j k => id3 j k i].map fun f =>
    (d.flatMap (fun j => d.map fun k => (f j k,true,p[j]!*p[k]!)),L))

def order (p : Array Nat) :=
  let val := fun i => p[i/25]! * p[i/5%5]! * p[i%5]! *
    (if i/25 == i/5%5 || i/25 == i%5 || i/5%5 == i%5 then 3 else 2)
  (List.range 125).mergeSort fun a b => val a ≥ val b

-- 0 undecided, 1 absent, 2 present.
abbrev State := Array Nat
def step (rows : List Row) (x : State) : Option State := do
  let mut y := x
  -- No label can be absent from every face in which it occurs twice.
  for i in d do
    guard (d.any fun j => y[id3 i i j]! != 1 || y[id3 i j i]! != 1 || y[id3 j i i]! != 1)
  for b in blocks do
    let mut free := 0
    let mut idx := 0
    for i in b do
      if y[i]! == 1 then
        free := 2
        break
      if y[i]! == 0 then
        free := free + 1
        idx := i
    if free == 0 then return ← none
    if free == 1 then y := y.set! idx 1
  let first := !(y.contains 2)
  for (row,L) in rows do
    let mut fixed := 0
    let mut rem := 0
    let mut todo : List Term := []
    for (i,sg,w) in row do
      if y[i]! == 0 then
        rem := rem + w
        todo := (i,sg,w)::todo
      else if (y[i]! == 2) == sg then
        fixed := fixed + w
    guard (fixed ≤ L && L ≤ fixed + rem)
    let target := L-fixed
    if target == 0 || target == rem then
      for (i,sg,_) in todo do
        y := y.set! i (if (target == rem) == sg then 2 else 1)
    else if first || todo.length ≤ 16 then
      for (i,sg,w) in todo do
        let mut possible := 1
        for (j,_,v) in todo do
          if i != j then possible := possible ||| (possible <<< v)
        let low := possible.testBit target
        let high := w ≤ target && possible.testBit (target-w)
        guard (low || high)
        if !(low && high) then y := y.set! i (if high == sg then 2 else 1)
    else
      for (i,sg,w) in todo do
        guard (target ≤ rem-w || w ≤ target)
        if target > rem-w || w > target then
          y := y.set! i (if (target > rem-w) == sg then 2 else 1)
  return y

def unsat (rows : List Row) (o : List Nat) (x : State) : Nat → Bool
  | 0 => false
  | gas+1 => Id.run do
    let some y := step rows x | return true
    if y != x then return unsat rows o y gas
    let some i := o.find? (fun j => y[j]! == 0) | return false
    return unsat rows o (y.set! i 2) gas && unsat rows o (y.set! i 1) gas

def solve (p : Problem) :=
  unsat (equations p.1 p.2) (order p.1) (Array.replicate 125 0) 130
def parts (n lo : Nat) : Nat → List (List Nat)
  | 0 => if n == 0 then [[]] else []
  | k+1 => (List.range (n/(k+1)+1)).flatMap fun i =>
      if i < lo then [] else (parts (n-i) i k).map (i :: ·)
def allWeights := ((List.range 31).flatMap fun n => parts n 1 5).filter fun w =>
  w.foldl Nat.gcd 0 == 1
def verify (ws : List (List Nat)) : Bool := Id.run do
  if signedRows.length != 90 || canonical.length != 6 || rays.length != 113 then return false
  if !(rays.all fun w => allWeights.contains w) then return false
  let jobs := cases ws
  if jobs.length != 1991 || (cases rays).length != 46 then return false
  let tasks := jobs.map fun p => Task.spawn fun _ => solve p
  return tasks.all (fun t => t.get)
end Rank
