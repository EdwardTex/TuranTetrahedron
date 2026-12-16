import Std
/-! A single transfer A → C. The exceptional vertex, if present, is
in B. Ordinary vertices in A, B, C have codes 0,1,2. Code 3 is the
exceptional vertex. The orientation of the pair off the moving vertex
is fixed whenever it meets the exceptional vertex. -/
namespace Transfer
def color (i : Nat) := if i == 3 then 1 else i
def valid (i j : Nat) (b : Bool) :=
  !(i == 3 && j == 3) &&
  (if i == 3 then b == (j == 2) else if j == 3 then b == (i == 0) else true)
def face (after : Bool) (i j : Nat) (b : Bool) :=
  let c := if after then 2 else 0
  let out := fun t => if after then t == 0 else t == 2 || t == 3
  let ix := color i != c && !(out i)
  let jx := color j != c && !(out j)
  let cross := color i != color j
  !(color i == c && color j == c) &&
    !(out i && out j) && !(ix && cross && b) && !(jx && cross && !b)
theorem preserve :
    ([0,1,2,3].all fun i => [0,1,2,3].all fun j => [true,false].all fun b =>
      !(valid i j b) || (face false i j b == face true i j b)) = true := by
  decide +kernel
#print axioms preserve
end Transfer
