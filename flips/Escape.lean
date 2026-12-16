import Std
/-! Two vertices with one special label trigger an entire row rewrite.
The table ranges over label tuples, allowing repeated labels. -/
namespace Escape
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
def V := List.range 15
def proj (i : Nat) := if i < 11 then i else [0,10,5,3][i-11]!
def orig : List Nat := [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def old (a b c : Nat) : Bool :=
  let i := proj a
  (orig[(proj b+11-i)%11]!).testBit ((proj c+11-i)%11)
def fixed (i : Nat) := [21,1344,42,1034][i-11]!
def nextLabel (i : Nat) := [12,13,11,11][i-11]!
def newRow (i k : Nat) : Bool :=
  k != i && ((fixed i).testBit (proj k) || k == nextLabel i)
def pivot (a b : Nat) : Bool := a == b && a >= 11
def face (a b c : Nat) : Bool :=
  if pivot a b then newRow a c else if pivot a c then newRow a b
  else if pivot b c then newRow b a else old a b c
def neighbors (a b : Nat) := V.foldr (fun c m => (face a b c).toNat + 2*m) 0
def table := V.map (fun a => V.map (neighbors a))
def get (a b : Nat) := table[a]![b]!
def test (a b c : Nat) : Bool :=
  ((get a b).testBit c == face a b c) &&
  ((get a b).testBit c == (get c a).testBit b) &&
  ((get a b).testBit c == (get b a).testBit c) &&
  (!(get a b).testBit c || (get a b &&& get b c &&& get a c == 0))
theorem allLabels : (V.all fun i => V.all fun j => V.all fun k => test i j k) = true := by
  decide +kernel
theorem rows : ([11,12,13,14].all fun i =>
    ((List.range 11).filter (old i i)).length == 3 &&
    ((List.range 11).filter (newRow i)).length == 3 &&
    (fixed i).testBit (proj i) &&
    !(fixed i).testBit (proj (nextLabel i)) &&
    !(old i i (nextLabel i)) &&
    (V.all fun j => !(old i i j && newRow i j))) = true := by
  decide +kernel
def choose2 (n : Nat) := n * (n-1) / 2
theorem ten : 3*choose2 3 + choose2 2 = 10 ∧ choose2 2*(3-2) = 1 := by decide +kernel
theorem at99 : 82863 + choose2 6 * (9-6) = 82908 := by decide +kernel
#print axioms allLabels
#print axioms rows
#print axioms ten
#print axioms at99
end Escape
