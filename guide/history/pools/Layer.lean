import Std
set_option maxHeartbeats 30000000
namespace Layer
-- Colours 0,1,2, type 2*i is active, 2*i+1 is outside.
abbrev T := Fin 6
def col (i : T) := i.val / 2
def core (i : T) : Bool := i.val % 2 == 0
def two (i j k : T) : Bool :=
  if core i && core j then core k && (col k+1)%3 == col i
  else (col i+1)%3 == col k
def face (i j k : T) : Bool :=
  if col i == col j then
    if col j == col k then
      (core i).toNat+(core j).toNat+(core k).toNat == 2
    else two i j k
  else if col i == col k then two i k j
  else if col j == col k then two j k i
  else true
theorem sym : ∀ i j k : T, face i j k = face j i k ∧ face i j k = face j k i := by decide +kernel
theorem free : ∀ i j k l : T, (face i j k && face i j l && face i k l && face j k l) = false := by
  decide +kernel
#print axioms sym
#print axioms free
end Layer
