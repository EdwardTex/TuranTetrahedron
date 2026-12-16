import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Shore
open Finset

-- For two orders which differ only by reversal within each of the two blocks.
theorem rectangle (eaa ebb eab baa bbb bab g a b : ℝ)
    (bound : eaa + ebb + 2*eab ≤ 2*g + baa + bbb + 2*bab)
    (aa : baa ≤ a^2/2) (bb : bbb ≤ b^2/2) (ea : 0 ≤ eaa) (eb : 0 ≤ ebb) :
    eab - bab ≤ g + (a^2+b^2)/4 := by linarith

-- Expansion when a new point gets mass t, and the old density becomes 1-t*g.
-- p is the old density, j is the edge density of its new link,
-- d = ∫ d_J*g, q is the independent mass used for the repeated new point.
theorem addPoint (p j d q h gg ggg o t : ℝ) :
    p - 3*t*p + 3*t^2*h - t^3*ggg +
      3*t*(j-2*t*d+t^2*gg) + 3*t^2*(q-t*o) - p =
    3*t*(j-p) + 3*t^2*(h-2*d+q) + t^3*(-ggg+3*gg-3*o) := by ring

theorem tangent (a b : ℝ) (h : ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, 0 < t → t ≤ δ → 3*t^2*a + t^3*b ≤ 0) : a ≤ 0 := by
  obtain ⟨δ, hd, h⟩ := h
  by_contra! ha
  let t := min δ (a/(|b|+1))
  have hp : 0 < |b|+1 := by linarith [abs_nonneg b]
  have ht : 0 < t := lt_min hd (div_pos ha hp)
  have hs : t*(|b|+1) ≤ a := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hb : 0 < 3*a+t*b := by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs b) ht.le]
  have hy := h t ht (min_le_left _ _)
  have hh := mul_pos (pow_pos ht 2) hb
  linarith

-- After localization, c is the constant coefficient, r the degree difference.
theorem sameDegree (c r k : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, c + 2*t*r + t^2*k ≤ 0) : r = 0 := by
  by_contra hn
  let t := r / (|k|+1)
  have hp : 0 < |k|+1 := by linarith [abs_nonneg k]
  have tn : t ≠ 0 := div_ne_zero hn hp.ne'
  have ht : t*(|k|+1) = r := div_mul_cancel₀ _ hp.ne'
  have a : 0 < 2*(|k|+1)+k := by linarith [neg_le_abs k, abs_nonneg k]
  have z := h t
  rw [← ht] at z
  linarith [mul_pos (sq_pos_of_ne_zero tn) a]

variable {V : Type} [Fintype V]

-- Integrating a changed degree over O. Vertices in S have degree unchanged.
theorem supply (w s o : V → ℝ) (J : V → V → ℝ)
    (same : ∀ i, o i = 1 → ∑ j, w j * s j * (1-J i j) = 0)
    (binary : ∀ i, o i = 0 ∨ o i = 1) :
    ∑ j, w j * s j * (∑ i, w i * o i * (1-J i j)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rcases binary i with hi | hi
  · simp [hi]
  rw [show (∑ j, w j * s j * (w i * o i * (1-J i j))) =
      w i * o i * (∑ j, w j * s j * (1-J i j)) from by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)]
  rw [same i hi, mul_zero]

theorem bound (p q2 b2 tri b : ℝ) (h : p+3*q2+3*b2-2*tri ≤ 1)
    (hb : 1/3 ≤ b) (hm : b^2 ≤ b2) (hq : b2 ≤ q2) (ht : tri ≤ b2) :
    p ≤ 5/9 := by nlinarith
theorem high (a b q h : ℝ) (lower : 1 - min a b ≤ h) (tail : a ≤ q)
    (upper : h ≤ 1-q) : a = q ∧ h = 1-q ∧ a ≤ b := by
  have u := min_le_left a b
  have v := min_le_right a b
  constructor
  · linarith
  constructor <;> linarith

#print axioms high
#print axioms rectangle
#print axioms addPoint
#print axioms tangent
#print axioms sameDegree
#print axioms supply
#print axioms bound
end Shore
