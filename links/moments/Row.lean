import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Row
-- First sign positive. P and N have three coordinates each.
theorem first (a b c d e f : ℝ) :
    2*((b+e+f)^2+(c+f+d)^2+(a+d+e)^2) -
    ((a+d)^2+(b+e)^2+(c+f)^2) + 2*(a*f+b*d+c*e) -
    2*(a+b+c+d+e+f)*(d+e+f) =
    (b+f)^2+(c+d)^2+(a+e)^2 := by ring

theorem inside (s a b c : ℝ) :
    2*(a^2+b^2+c^2)-2*s*(a+b+c-s) =
      ((2*a-s)^2+(2*b-s)^2+(2*c-s)^2+s^2)/2 := by ring

theorem baseline (x o r s : ℝ) :
    (s-x-o-r)^2 = x^2 + 2*x*o + 2*x*r + (o+r)^2 -
    2*s*(x+o+r) + s^2 := by ring

theorem constantPart (k s : ℝ) :
    s^2-2*s*(s+k*s)+3*k*s^2 = (k-1)*s^2 := by ring

theorem combine (k s y w q a d b : ℝ)
    (code : d+k*y=(2*k-1)*s^2-w)
    (link : a=k*y+k*(k-1)*s^2+w+q)
    (hw : 0 ≤ w) (hq : 2*w ≤ q) (hk : 1 ≤ k) (hb : b = k*y) :
    b ≤ a ∧ 0 ≤ a+d ∧ (s=0 → 0 ≤ a+3*d+2*b) := by
  have h : 0 ≤ k*(k-1)*s^2 := by
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have z : 0 ≤ (2*k-1)*s^2 := mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨by linarith, by linarith, ?_⟩
  intro hs
  rw [hs] at code link
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero] at code link
  linarith
end Row
#print axioms Row.first
#print axioms Row.inside
#print axioms Row.baseline
#print axioms Row.constantPart
#print axioms Row.combine
