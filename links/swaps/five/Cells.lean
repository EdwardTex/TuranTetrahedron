import Rank

namespace Cells
open Rank
abbrev Pt := List Nat
abbrev Cone := List Pt
def eval (p : Pt) (r : Vec) : Int :=
  (p.zip r.toList).foldl (fun z t => z + (t.1 : Int)*t.2) 0

def start : Cone := d.map fun i => d.map fun j => if i+j ≥ 4 then 1 else 0
def base : List Vec :=
  (d.map fun i => (d.map (fun j => if i == j then (1:Int) else 0)).toArray) ++
  ((List.range 4).map fun i => (d.map (fun j => if i == j then (1:Int) else if i+1 == j then -1 else 0)).toArray)
def meet (p q : Pt) (a b : Nat) : Pt :=
  let v := (p.zip q).map fun t => b*t.1 + a*t.2
  let g := v.foldl Nat.gcd 0
  v.map (· / g)
def pieces (c : Cone) (r : Vec) : List Cone := Id.run do
  let u := c.filter fun p => eval p r < 0
  let v := c.filter fun p => eval p r > 0
  let z := c.filter fun p => eval p r == 0
  if u.isEmpty || v.isEmpty then return [c,z]
  let cross := u.flatMap fun p => v.map fun q =>
    meet p q (eval p r).natAbs (eval q r).natAbs
  let e := (z ++ cross).eraseDups
  return [u ++ e,v ++ e,e]

def tight (p : Pt) : Nat := (base ++ signedRows).foldl
  (fun z r => 2*z + if eval p r == 0 then 1 else 0) 0

def generate (rows : List Vec) : List Cone := Id.run do
  let mut known : Std.HashMap Pt Nat := {}
  let mut keep := [start]
  let mut mask := (2^base.length-1) * 2^signedRows.length
  let mut bit := 2^signedRows.length
  for r in rows do
    bit := bit / 2
    mask := mask ||| bit
    let mut seen : Std.HashSet Cone := {}
    for c in keep do
      for s in pieces c r do
        if !(s.any (fun p => p.head! > 0)) then continue
        let mut tagged := []
        for p in s do
          if !known.contains p then known := known.insert p (tight p)
          tagged := (p,known[p]! &&& mask) :: tagged
        let rays := tagged.filterMap fun (p,t) =>
          if tagged.any (fun (_,h) => h != t && h &&& t == t) then none else some p
        seen := seen.insert rays.mergeSort
    keep := seen.toList
  return keep.mergeSort
end Cells
