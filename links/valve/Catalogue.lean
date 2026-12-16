import Std
namespace Valve

def check (n k b : Nat) (o g : Array Nat) : Bool := Id.run do
  if n < 3 || o.size != n || g.size != n then return false
  let V := List.range n
  let counts := fun x : Nat => (V.filter x.testBit).length
  let gap := if n == 7 && k == 3 then 1 else 0
  if counts b > 2 || b ≥ 2^n then return false
  let a := o.foldl (fun t x => t + counts x) 0
  if a + gap != n*n/3 then return false
  let inc := Array.ofFn (n := n) fun i =>
    V.foldl (fun s j => if o[j]!.testBit i.val then s ||| (1 <<< j) else s) 0
  let adj := fun x => o[x]! ||| inc[x]!
  let size := fun x => n - counts (adj x)
  let mut drift : Int := 0
  let mut total := 0
  let mut kept := 0
  for x in V do
    let q := counts o[x]!
    let m := n - counts (adj x)
    if o[x]! ≥ 2^n || o[x]!.testBit x || (o[x]! &&& inc[x]!) != 0 then return false
    if q < n/3 || (n+2)/3 < q then return false
    if gap == 0 && (m < n/3 || (n+2)/3 < m) then return false
    for y in V do
      if y ≤ x then continue
      if !((adj x).testBit y) then
        drift := drift + ((b.testBit y).toNat - (b.testBit x).toNat : Int) *
          (size x - size y : Int)
      for z in V do
        if z ≤ y then continue
        let deg := fun i j l => (o[i]!.testBit j).toNat + (o[i]!.testBit l).toNat
        let dx := deg x y z
        let dy := deg y z x
        let dz := deg z x y
        let arcs := dx + dy + dz
        let one := fun i j l =>
          o[i]!.testBit j && (inc[i]! &&& o[j]! &&& o[l]!) == 0
        let take := if arcs == 1 then
          one x y z || one y x z || one x z y || one z x y || one y z x || one z y x
          else arcs ≥ 2 && dx ≤ 1 && dy ≤ 1 && dz ≤ 1
        if take != g[x]!.testBit (n*y+z) then return false
        if arcs == 1 then
          let bx := b.testBit x
          let byy := b.testBit y
          let bz := b.testBit z
          if bx.toNat + byy.toNat + bz.toNat != 1 then return false
          let hits := (bx && (adj x).testBit y) || (bx && (adj x).testBit z) ||
            (byy && (adj y).testBit x) || (byy && (adj y).testBit z) ||
            (bz && (adj z).testBit x) || (bz && (adj z).testBit y)
          if hits != take then return false
          total := total+1
          if take then kept := kept+1
  return drift == -(3*gap : Int) && 3*kept + 3*gap == 2*total

def batch (xs : List (Nat × Nat × Nat × Array Nat × Array Nat)) : Bool :=
  xs.length == 218 && xs.all fun (n,k,b,o,g) => check n k b o g
end Valve
