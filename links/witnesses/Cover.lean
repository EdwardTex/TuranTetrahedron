import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Witnesses
set_option maxHeartbeats 1800000
noncomputable section

-- The two possible connector faces would complete a tetrahedron.
theorem unique (w1 w2 a b : Bool) (safe : (w1 && w2 && a && b) = false)
    (h : (w1 && w2) = true) : (a && b) = false := by
  rw [h] at safe
  exact safe

-- Ordered pairs of unmarked witnesses either have no connector or form
-- an uncovered edge. The inequality applies to soft marking as well.
theorem pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ub : b ≤ 1) (e : Bool) :
    (1-a)*(1-b) ≤ (if e then 0 else (1:ℝ)) +
      (if e then (1-a)*(1-b) else 0) := by
  cases e <;> simp
  nlinarith

-- t is total witness mass, d is nonconnector pair mass, b is marked
-- witness mass, z is the remaining connector pair mass, g the F frequency.
theorem cover (p t d b z g : ℝ) (dense : 5/9 ≤ p)
    (seven : 10^6*p - 695956*g ≤ 325382)
    (first : 10^6*p - 5051277*(t-3*d) ≤ 29675)
    (second : 10^6*p - 2518925*(t-6*d) ≤ 380902)
    (cs : (t-b)^2 ≤ (1-p)*(d+z)) (nonneg : 0 ≤ d+z) :
    33/100 < g ∧ 1/15 < b+3*z ∧ 12/25*t < b+78/25*z := by
  have h : 9*(t-b)^2 ≤ 4*(d+z) := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · linarith [sq_nonneg (t-b-2/27)]
  · linarith [sq_nonneg (t-b-25/351)]

theorem matching (t m b : ℝ) (mark : b ≤ 2*m)
    (mass : 1/15 < b) (ratio : 12/25*t < b) :
    1/30 < m ∧ 6/25*t < m := by constructor <;> linarith

theorem taper (q i : ℝ) (hq : 0 ≤ q) (hi : 0 ≤ i) :
    27*q*(q+i)^2 ≤ 4*(2*q+i)^3 := by
  nlinarith [mul_nonneg (sq_nonneg (q-i)) (show 0 ≤ 5*q+4*i by linarith)]

theorem charge (b z j r : ℝ) (force : 1/15 < b+3*z)
    (target : b ≤ 3*j) (tapered : 27*j ≤ 4*r) :
    1/45 < j+z ∧ 3/20 < r+27/4*z := by constructor <;> linarith

#print axioms unique
#print axioms pair
#print axioms cover
#print axioms matching
#print axioms taper
#print axioms charge
end
end Witnesses

namespace Witnesses
-- For a seven-face set with central triple Y now inserted, at least one
-- of three old faces through each witness must disappear. The two other
-- old nonedges both use both witnesses, so they remain absent for an S edit.
theorem drop (a b c d e f g : ℕ) (X : a+b+c ≤ 2) (Y : d+e+f ≤ 2)
    (connector : g ≤ 1) : 1+(a+b+c)+(d+e+f)+g ≤ 6 := by omega

theorem counted (cover lost touched : ℕ) (cost : cover ≤ touched + lost) :
    cover - touched ≤ lost := by omega
#print axioms drop
#print axioms counted
end Witnesses
