import Std
namespace TenTypes
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
abbrev V := Fin 10
def col (i : V) : Nat := if i.val < 4 then 0 else if i.val < 7 then 1 else 2
def rest (i : V) : Bool := i.val == 3 || i.val == 6 || i.val == 9
def mark (i j : V) : Bool :=
  if col i != col j || rest i || rest j then false
  else if col i == 0 then !(min i.val j.val == 0 && max i.val j.val == 2)
  else min i.val j.val == 4 || min i.val j.val == 7
def two (i j z : V) : Bool :=
  if col i == col j && col j != col z then
    if (col i + 1) % 3 == col z then !(mark i j)
    else mark i j && (if col i == 0 then z.val == 7
      else if col i == 2 then z.val == 4
      else if max i.val j.val == 5 then z.val == 1 || z.val == 2
      else z.val == 0 || z.val == 1)
  else false
def face (i j k : V) : Bool :=
  if col i == col j && col j == col k then
    (rest i && mark j k) || (rest j && mark k i) || (rest k && mark i j)
  else if col i != col j && col j != col k && col i != col k then true
  else two i j k || two j k i || two k i j
theorem free : ∀ i j k l : V,
    (face i j k && face i j l && face i k l && face j k l) = false := by
  decide +kernel
theorem symmetry : ∀ i j k : V, face i j k = face j i k ∧ face i j k = face j k i := by
  decide +kernel
theorem signs : 11*1599 = 10*1700+588+1 ∧
    10000 < 3*(2*39^3 : Nat) := by decide +kernel
#print axioms free
#print axioms symmetry
#print axioms signs
end TenTypes
