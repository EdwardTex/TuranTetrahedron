import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Margin
variable {p p' g d a t m : ℝ}
theorem balance (h : p' ≥ p - 6*d*t^2 + 6*a*(2*t-g)) (hmax : p' ≤ p) :
    a*(2*t-g) ≤ d*t^2 := by linarith
theorem positive (ha : 0 < a) (hm : 0 < m) (hd : d ≤ 1)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ m → a*(2*t-g) ≤ d*t^2) :
    min m a ≤ g := by
  let u := min m a
  have hu : 0 < u := lt_min hm ha
  have h1 : u ≤ a := min_le_right _ _
  have h2 : d*u^2 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg u)]
  have h3 := h u hu.le (min_le_left _ _)
  change u ≤ g
  apply le_of_mul_le_mul_left _ ha
  nlinarith [mul_le_mul_of_nonneg_right h1 hu.le]
theorem optimal (h : a*(2*t-g) ≤ d*t^2) (ht : d*t = a) (ha : 0 < a) :
    t ≤ g := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [congrArg (· * t) ht]
theorem full (ha : 0 < a) (hm : 0 < m) (hd : d ≤ 1) (hg : g < m)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ m → a*(2*t-g) ≤ d*t^2) : a ≤ g := by
  rcases min_le_iff.mp (positive ha hm hd h) with hh | hh
  · exact False.elim (not_le.mpr hg hh)
  · exact hh
#print axioms full
theorem seven :
    (24/49:ℝ) - 3*(4/7)*(1/28)^2 - 3*(1/28)^3 + 6*(1/49)*(2*(1/28)-0) = 10893/21952 := by
  ring
#print axioms balance
#print axioms positive
#print axioms optimal
#print axioms seven
end Margin
