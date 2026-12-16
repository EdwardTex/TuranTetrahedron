import Std
namespace Wake
-- b is an absent arc, f is forward, r is reverse.
inductive Rel | b | f | r deriving DecidableEq
open Rel

-- Source-free, with at least one arc. Positions i<j<k use ij,ik,jk.
def required (x y z : Rel) :=
  !(x == b && y == b && z == b) && !(x == f && y == f) &&
  !(x == r && z == f) && !(y == r && z == r)

def bad (ab ac ad bc bd cd : Rel) :=
  required ab ac bc && required ab ad bd &&
  required ac ad cd && required bc bd cd

theorem square (ac bd : Rel) (a : ac ≠ b) (d : bd ≠ b) :
    bad b ac b b bd b = true := by
  cases ac <;> cases bd <;> first | rfl | contradiction

theorem step (ad : Rel) (a : ad ≠ b) : bad b r ad b f b = true := by
  cases ad <;> first | rfl | contradiction

theorem forward3 : bad b f r b f b = true := by rfl
theorem forwardLong : bad b f r b f f = true := by rfl

-- Order x,y,z,u, with x~y and x->z. In the second test u points to y.
theorem opposite (zu : Rel) : bad b f b b f zu = true := by cases zu <;> rfl
theorem predecessor (yz zu : Rel) (ok : bad b f b yz r zu = false)
    (a : yz ≠ r) : zu = r := by
  cases yz <;> cases zu <;> first | rfl | contradiction

-- A real blank triple xyz. A fourth point u with x->u.
-- If y or z also points to u, or u is adjacent to exactly one, contradiction.
theorem fourth (yu zu : Rel)
    (safe : (required b f yu && required b f zu && required b yu zu) = false) :
    (yu = b ∧ zu = b) ∨ (yu = r ∧ zu = r) := by
  cases yu <;> cases zu <;> simp_all [required]

-- Sum of the three disjoint source charges and the blank charge on a triple.
theorem ledger (x y z : Rel) :
    (required x y z).toNat + (x == f && y == f).toNat +
    (x == r && z == f).toNat + (y == r && z == r).toNat +
    (x == b && y == b && z == b).toNat = 1 := by
  cases x <;> cases y <;> cases z <;> rfl

#print axioms square
#print axioms step
#print axioms forward3
#print axioms forwardLong
#print axioms opposite
#print axioms predecessor
#print axioms fourth
#print axioms ledger
end Wake
