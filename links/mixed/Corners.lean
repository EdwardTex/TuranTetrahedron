import Std
namespace Mixed
-- Directions 0,1,2 mean blank, forward and reverse around a cyclic order.
-- Twice the missing-face price at the first endpoint.
def price (a c : Nat) :=
  if a == 1 && c == 2 then 6
  else if a == 0 && c == 0 then 2
  else if (a == 1 && c == 0) || (a == 0 && c == 2) then 3
  else 0
def ring3 (a b c : Nat) := a != 0 && a == b && b == c
def each (p : Nat → Bool) := p 0 && p 1 && p 2
theorem missing : (each fun a => each fun b => each fun c =>
    price a c + price b a + price c b + (if ring3 a b c then 6 else 0) ≤ 6) = true := by
  decide +kernel

-- Inclusion-exclusion for the two possible missing cross edges.
theorem holes (edge left right : Bool) :
    (edge.toNat + ((!left) && (!right)).toNat) ≤
    (!left).toNat + (!right).toNat + (edge && left && right).toNat := by
  cases edge <;> cases left <;> cases right <;> decide
#print axioms missing
#print axioms holes
end Mixed
