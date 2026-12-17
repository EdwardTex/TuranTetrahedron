import Std
namespace Obstruction
-- The four types are active K, other K, special W, other W.
inductive V where
  | active | other | special | leaf
deriving DecidableEq
open V
def inK (x : V) := x == active || x == other
def two (x y z : V) : Bool :=
  if inK x && inK y && !(inK z) then
    !(x == active && y == active && z == special)
  else if !(inK x) && !(inK y) && z == active then
    x == special || y == special
  else false
def face (x y z : V) := two x y z || two y z x || two z x y
theorem free (i j k l : V) :
    (face i j k && face i j l && face i k l && face j k l) = false := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide
theorem symmetry (i j k : V) :
    face i j k = face j i k ∧ face i j k = face j k i := by
  cases i <;> cases j <;> cases k <;> decide
def wt (x : V) : Nat := match x with
  | active => 2
  | other => 7
  | special => 2
  | leaf => 1
def vertices : List V := [active,other,special,leaf]
def total : Nat := (vertices.map fun i => (vertices.map fun j =>
  (vertices.map fun k => if face i j k then wt i * wt j * wt k else 0).sum).sum).sum
-- In units 1/3, K has mass 9 and W has mass 3.
theorem tally : (9^2 + 3^2)*3 = 19 + total/3 := by decide +kernel
#print axioms free
#print axioms symmetry
#print axioms tally
end Obstruction
