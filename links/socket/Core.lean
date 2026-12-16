import Std

namespace PairCore
-- On a four-set, d is the common face xyz and a,b,c are the other
-- faces xyw, xzw, yzw. The two replacements both set d to false.
def legal (a b c d : Bool) := !(a && b && c && d)
theorem four (a b c d u v : Bool) :
    legal a b c d = true →
    legal u b c false = true ∧ legal a v c false = true ∧
    legal u v c false = true := by simp [legal]

-- The other three vertices consist of the two remaining points and a
-- pivot endpoint. The independence test is exact on a one-pivot four-set.
theorem one (s t a b : Bool) :
    legal s t a b = true ↔ ((s && t) = true → (a && b) = false) := by
  cases s <;> cases t <;> cases a <;> cases b <;> decide

-- Counts excluding the common old face. If neither single replacement
-- nor their union can improve, at most one replacement is neutral.
theorem pair (a b c u v : Nat) (h : c+u+v ≤ c+a+b+1)
    (hu : u = a+1) (hv : v = b+1) : False := by omega

theorem twoOfThree (x y z : Nat)
    (xy : x+y ≥ 1) (yz : y+z ≥ 1) (zx : z+x ≥ 1) : x+y+z ≥ 2 := by omega

#print axioms four
#print axioms one
#print axioms pair
#print axioms twoOfThree
end PairCore
