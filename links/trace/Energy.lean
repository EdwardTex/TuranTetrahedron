import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace TraceRule
open Finset

theorem signCancel (p t c : ℝ) (h : 0 < t)
    (a : p + t^3*c ≤ p) (b : p - t^3*c ≤ p) : c = 0 := by
  have h' : 0 < t^3 := pow_pos h _
  apply (mul_eq_zero.mp (show t^3*c = 0 by linarith)).resolve_left h'.ne'

-- The covariance of a signed change is detected in a centred pair kernel.
theorem centered (a b c d s t u v m : ℝ) :
    (s+u-m-a) + (t+v-m-d) - (s+v-m-b) - (t+u-m-c) =
      b+c-a-d := by ring

theorem energy {ι : Type} [Fintype ι] (p : ι → ℝ) (G : ι → ι → ℝ)
    (total : ∑ i, p i = 1)
    (center : ∀ i, ∑ j, p j * G i j = 0) :
    (∑ i, p i * ∑ j, p j * (G i i + G j j - 2 * G i j)) =
      2 * ∑ i, p i * G i i := by
  have row (i : ι) :
      (∑ j, p j * (G i i + G j j - 2 * G i j)) =
      G i i + ∑ j, p j * G j j := by
    simp_rw [mul_sub, mul_add, show ∀ j, p j * (2 * G i j) = 2 * (p j * G i j)
      from fun j => by ring]
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, total, center]
    ring
  simp_rw [row, mul_add]
  rw [sum_add_distrib, ← sum_mul, total]
  ring


theorem traceGap (P Q T k C : ℝ) (diag : Q = P - T - k/2)
    (lo : C ≤ k + k) (hi : k+k ≤ 3*C) :
    C ≤ 4*(P-Q-T) ∧ 4*(P-Q-T) ≤ 3*C := by constructor <;> linarith

theorem grid (a y z : ℝ) (h : (y-a)*(y-z) ≥ 0) (p : ℝ) :
    (p-a)*(z-p) + (a+z-2*p)*(y-p) ≤ (y-p)^2 := by nlinarith

theorem integerTest (p a z d mass : ℝ)
    (positive : 0 < mass)
    (bounds : mass*((p-a)*(z-p)) ≤ 6*d)
    (zero : d ≤ 0) (lower : a ≤ p) (upper : p < z) : p = a := by
  by_contra ne
  have ha : 0 < p-a := sub_pos.mpr (lt_of_le_of_ne lower (Ne.symm ne))
  linarith [mul_pos positive (mul_pos ha (sub_pos.mpr upper))]

-- The single inequality used when compressing to any five-dimensional
-- subspace. b is the trace outside the compression and d the tail inside.
theorem exhausted (P A Q s b d : ℝ)
    (budget : s + d + b = P - Q) (embed : A ≤ Q)
    (tail : 0 ≤ d) (outside : 0 ≤ b) :
    0 ≤ P - A - s ∧ (P - A - s ≤ 0 → b = 0 ∧ d = 0 ∧ A = Q) := by
  refine ⟨by linarith, fun h => ⟨?_, ?_, ?_⟩⟩ <;> linarith

theorem supportDrop (p u c : ℝ) (pos : 0 < u)
    (left : p - u^3*c ≤ p) (right : p + u^3*c ≤ p) :
    ∀ t : ℝ, p + t^3*c = p := by
  have h := signCancel p u c pos right left
  intro t
  rw [h, mul_zero, add_zero]

theorem linkGain (t a : ℝ) (pos : 0 < t) (small : t < a) :
    0 < 2*t*a-2*t^2 := by nlinarith [mul_pos pos (sub_pos.mpr small)]

theorem compare (x y z : ℝ) (neg : x+y-2*z < 0) :
    ¬(z ≤ x ∧ z ≤ y) := by
  rintro ⟨a,b⟩
  linarith

#print axioms exhausted
#print axioms supportDrop
#print axioms linkGain
#print axioms compare
#print axioms signCancel
#print axioms centered
#print axioms energy
#print axioms traceGap
#print axioms grid
#print axioms integerTest
end TraceRule
