import Cuts
import Std

namespace Bound
abbrev Pt := List Nat
abbrev Word := Nat × Nat × Nat
def d := List.range 5
def words := d.flatMap fun i => d.flatMap fun j => d.filterMap fun k =>
  if i ≤ j && j ≤ k && i < k then some (i,j,k) else none
def quads := d.flatMap fun i => d.flatMap fun j => d.flatMap fun k =>
  d.filterMap fun l => if i ≤ j && j ≤ k && k ≤ l then some
    [(i,j,k),(i,j,l),(i,k,l),(j,k,l)] else none
def mixed (l : Nat) (t : Word) := t.1 < l && l ≤ t.2.2
def clauses (k l : Nat) (ws : List Word) :=
  ((quads.filterMap fun q =>
    if q.any (fun t => t.2.2 ≥ k) && q.all (fun t => ws.contains t || mixed l t) then
      some (q.foldl (fun b t => if ws.contains t then b ||| (1 <<< ws.idxOf t) else b) (0:Nat))
    else none).eraseDups).mergeSort fun i j => i ≤ j

-- An assignment can only lose bits. Split on the first deleted bit of
-- a surviving forbidden set. Retain only maximal leaves.
def leaves (n : Nat) (cs ts : List Nat) (live fixed : Nat) (out : Array Nat) : Array Nat :=
  match ts with
  | [] => Id.run do
    for i in [:n] do
      if !live.testBit i then
        let v := live ||| (1 <<< i)
        if !cs.any (fun c => (v &&& c) == c) then return out
    return out.push live
  | c::rest => Id.run do
    if (c &&& live) != c then return leaves n cs rest live fixed out
    let mut z := out
    let mut f := fixed
    for i in [:n] do
      if c.testBit i && !f.testBit i then
        z := leaves n cs rest (live ^^^ (1 <<< i)) f z
        f := f ||| (1 <<< i)
    return z
termination_by ts.length
decreasing_by all_goals simp

def base (k l : Nat) : Array Pt :=
  if k == 0 then (d.map fun j => d.map fun i => if i ≤ j then 1 else 0).toArray
  else ((d.filter (· < l) |>.flatMap fun i => d.filterMap fun j =>
     if l ≤ j && j < k then some (d.map fun a => if a == i || a == j then 1 else 0) else none)
    ++ (d.filter (· ≥ k) |>.map fun j => d.map fun i => if i == j then 1 else 0)).toArray

abbrev Test := Pt × Pt × Pt
def tests (r : Array Pt) := (List.range r.size).flatMap fun i =>
  (List.range (i+1)).flatMap fun j => (List.range (j+1)).map fun k =>
    let t := [r[i]!,r[j]!,r[k]!].mergeSort
    (t[0]!,t[1]!,t[2]!)
def parse (r : Array Pt) (s : List Char) : Nat → Option (List Test × List Char)
  | 0 => none
  | fuel+1 => do
    match s with
    | '-'::t => return (tests r,t)
    | '('::a::b::t =>
      let i := a.toNat - '0'.toNat
      let j := b.toNat - '0'.toNat
      guard (i < j && j < r.size)
      let z := List.zipWith (· + ·) r[i]! r[j]!
      let (u,t') ← parse (r.set! i z) t fuel
      let (v,')'::t'') ← parse (r.set! j z) t' fuel | none
      return (u++v,t'')
    | _ => none

def polar (t : Test) (r : Word) :=
  let (x,y,z) := t
  let (i,j,k) := r
  let m := if i == j || j == k then 3 else 6
  m * (x[i]! * y[j]! * z[k]! + x[i]! * z[j]! * y[k]! +
       y[i]! * x[j]! * z[k]! + y[i]! * z[j]! * x[k]! +
       z[i]! * x[j]! * y[k]! + z[i]! * y[j]! * x[k]!)

def chunk (arr : Array Nat) (offset : Nat) : Array Nat := Id.run do
  let mut a := #[0]
  for i in [:10] do
    let x := arr[offset+i]?.getD 0
    let n := a.size
    for j in [:n] do a := a.push (a[j]!+x)
  return a
def verify (k : Nat) (ws inside : List Word) (ms : Array Nat) (t : Test) : Bool := Id.run do
  let (x,y,z) := t
  let total := 10*x.sum*y.sum*z.sum
  let internal := 2*(inside.map (polar t)).sum
  let gap := if x == y && y == z && (x.take k).sum > 0 then 1 else 0
  if total < internal + gap then return false
  let delta := total - internal - gap
  let cost := (ws.map fun w => 3*polar t w).toArray
  let a := chunk cost 0
  let b := chunk cost 10
  let c := chunk cost 20
  for m in ms do
    if a[m &&& 1023]! + b[(m >>> 10) &&& 1023]! + c[m >>> 20]! > delta then
      return false
  return true
def check (p : Nat × Nat × String) : Bool := Id.run do
  let (k,l,s) := p
  let ws := words.filter fun t => t.2.2 ≥ k
  let inside := words.filter fun t => t.2.2 < k && mixed l t
  let cs := clauses k l ws
  let ms := leaves ws.length cs cs ((1 <<< ws.length)-1) 0 #[]
  let some (tt,[]) := parse (base k l) s.toList 64 | return false
  let uniq := (tt.mergeSort fun a b => compare a b != .gt).eraseReps
  if ms.size == 0 || ws.length > 30 then return false
  return uniq.all (verify k ws inside ms)
end Bound
