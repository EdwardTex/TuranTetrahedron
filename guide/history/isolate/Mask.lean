import Std
namespace Mask
def bit (x : Bool) : Nat := if x then 1 else 0
def row (i k e h : Bool) : Nat :=
   bit (i || k) - bit (!e && h && (i || k))
-- The E-edge uses the reserved region on both orders. Cross terms in f²
-- are exactly the extra resource needed if the two sets meet an E-edge.
theorem split : ∀ i k j l e h : Bool, !(i && j) → !(k && l) →
    row j l e h + bit ((i || k) && e) ≤
      row (i || j) (k || l) e h + bit ((i && l) || (k && j)) := by decide +kernel

def outside (a b : Bool) := !(a && b)
abbrev keep (a b c d : Bool) := bit a + bit b + bit c + bit d ≤ 2

theorem pairing : ∀ a b c d : Bool,
    outside a b → outside c d → keep a b c d := by decide +kernel
theorem triple : ∀ a b c d : Bool,
    keep a b c d → !(a && b && c) := by decide +kernel
theorem residue : ∀ a b c : Bool,
    outside a b → !(a && b && c) := by decide +kernel
#print axioms split
#print axioms pairing
#print axioms triple
#print axioms residue
end Mask
