import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Example

theorem starBound (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (leaves : 0 ≤ c+d+e+f) (total : a+b+c+d+e+f=1) :
    6*(a*(c+d)*(e+f)+b*(c+e)*(d+f)) ≤ 2/9 := by
  have h := mul_nonneg (show 0 ≤ 4-3*(a+b) from by linarith)
    (sq_nonneg (1-3*(a+b)))
  have L : c+d+e+f = 1-(a+b) := by linarith
  have h₁ : 4*(c+d)*(e+f) ≤ (1-(a+b))^2 := by
    rw [← L]
    nlinarith [sq_nonneg (c+d-e-f)]
  have h₂ : 4*(c+e)*(d+f) ≤ (1-(a+b))^2 := by
    rw [← L]
    nlinarith [sq_nonneg (c+e-d-f)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

end Example
#print axioms Example.starBound
