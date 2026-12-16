import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Echo
open Finset

theorem bothDirections (a b : ℝ) :
    3*a^2*b+3*b^2*a-(b^3+b^3+3*(a-b)*b^2) = 3*a^2*b+b^3 := by ring

-- Integrate 6 times min on a square [l,h]^2, and on a rectangle below the diagonal.
theorem layers (l h : ℝ) :
    2*(h-l)^3 + 6*l*(h-l)^2 = 2*h^3 - 6*l^2*h + 4*l^3 := by ring

-- w is one cell's mass. Three collision events, with the triple diagonal
-- counted three times. joint is the contribution of all-equal cells.
theorem collisions (p sample same joint n : ℝ)
    (pos : 0 < n) (nonneg : 0 ≤ joint)
    (eq : p = sample+3*same/n-2*joint) : n*(p-sample)/3 ≤ same := by
  have a : n*(3*same/n) = 3*same := mul_div_cancel₀ _ pos.ne'
  nlinarith [mul_nonneg pos.le nonneg]

theorem completion (p sample score deficit n : ℝ)
    (pos : 0 < n)
    (h : sample + 3*score/n ≤ p) (d : deficit = n*(p-sample)/3) :
    score ≤ deficit := by
  have a := (div_le_iff₀ pos).mp (show 3*score/n ≤ p-sample by linarith)
  linarith

-- e is the residual link density on mass 1-c, q the largest independent mass.
-- Use the degree estimate twice and Mantel once.
theorem rootBound (p e q c r : ℝ)
    (count : p ≤ e+2*c-c^2-2*r)
    (degree : e ≤ q*(1-c)) (mantel : 2*e ≤ (1-c)^2) :
    p + 2*(r-q^2) + (5/3)*(q-1/3)^2 + (1/2)*(c-1/3)^2 +
      (1/3)*(q+c-2/3)^2 ≤ 5/9 + (8/9)*(c-q) := by linarith

theorem chargeSum {V : Type} [Fintype V] (w : V → ℝ) (a : V → V → ℝ)
    (q r : V → ℝ) (out : ∀ i, q i = ∑ j, w j * a i j)
    (inc : ∀ j, r j = ∑ i, w i * q i * a i j) :
    ∑ j, w j * r j = ∑ i, w i * (q i)^2 := by
  simp_rw [inc, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j, w i * q i * (w j * a i j) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← Finset.mul_sum, ← out]; ring

theorem gap (p q budget c : ℝ) (upper : p ≤ 5/9 + (8/9)*(c-q))
    (strata : budget ≤ q) : budget + 9/8*(p-5/9) ≤ c := by linarith

#print axioms bothDirections
#print axioms layers
#print axioms collisions
#print axioms completion
#print axioms rootBound
#print axioms chargeSum
#print axioms gap
end Echo
