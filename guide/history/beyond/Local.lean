import Std
namespace Local
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

-- Type i to type j when H(i,i,j) holds. Symmetry is expressed as
-- invariance under swapping the first two arguments and cycling.
variable {V : Type} (H : V → V → V → Prop)
  (sw : ∀ x y z, H x y z → H y x z)
  (rot : ∀ x y z, H x y z → H y z x)
  (free : ∀ a b c d, H a b c → H a b d → H a c d → H b c d → False)
include free in
theorem loop (x : V) : ¬ H x x x := fun h => free x x x x h h h h
include rot free in
theorem asymmetric (x y : V) : H x x y → ¬ H y y x := by
  intro h q
  have k := rot _ _ _ (rot _ _ _ q)
  exact free x x y y h h k k
include free in
theorem noSource (x y z : V) (edge : H x y z) : ¬(H x x y ∧ H x x z) :=
  fun h => free x x y z h.1 h.2 edge edge

def adj (x y : V) : Prop := H x x y ∨ H y y x
-- A cone under cloning x,y and retaining z once
def cone (x y z : V) : Prop :=
  H x y z ∧ ¬adj H x y ∧ ¬H x x z ∧ ¬H y y z

include sw rot free in
theorem enoughArcs (noCone : ∀ x y z, ¬ cone H x y z)
    (x y z : V) (edge : H x y z) : adj H x y ∨ adj H x z := by
  by_cases e : adj H x y
  · exact Or.inl e
  right
  by_cases a : H y y z
  · by_cases b : adj H x z
    · exact b
    exact False.elim (noCone x z y ⟨rot _ _ _ (sw _ _ _ edge), b,
      fun t => e (.inl t), asymmetric H rot free y z a⟩)
  · by_cases b : H x x z
    · exact Or.inl b
    exact False.elim (noCone x y z ⟨edge,e,b,a⟩)

def classic (a b c : Nat) : Bool :=
  (a != b && b != c && c != a) ||
  (a == b && c == (a+1)%3) ||
  (b == c && a == (b+1)%3) ||
  (c == a && b == (c+1)%3)
theorem classicalFree : ∀ a b c d : Fin 3, ¬(classic a b c ∧ classic a b d ∧
    classic a c d ∧ classic b c d) := by decide +kernel
theorem classicalNoCone : ∀ h a b c d : Fin 3, ¬(
    classic h a c ∧ classic h a d ∧ classic h b c ∧ classic h b d ∧
    ¬classic h a b ∧ ¬classic h c d ∧ ¬classic a b c ∧ ¬classic a b d ∧
    ¬classic a c d ∧ ¬classic b c d) := by decide +kernel
#print axioms asymmetric
#print axioms noSource
#print axioms enoughArcs
#print axioms classicalFree
#print axioms classicalNoCone
end Local
