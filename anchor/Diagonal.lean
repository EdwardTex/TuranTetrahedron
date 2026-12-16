import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Diagonal
set_option maxHeartbeats 1200000
/-- s = 1 - 1/l; D is the mean number of extensions divided by l.
z is the positive square root of two. -/
theorem distinct (s D z : ℝ) (hs : 0 ≤ s) (hh : s ≤ 1)
    (hz : 1 ≤ z) (hz2 : z^2 = 2)
    (cost : 2*D*(D-(1-s)) ≤ s) :
    2*s*D + (1-s) ≤ z := by
  have hu : z < 17/12 := by nlinarith
  have h1 : (2*D-(1-s))^2 ≤ 1+s^2 := by nlinarith only [cost]
  have h2 : (s*(2*D-(1-s)))^2 ≤ (z-1+s^2)^2 := by
    have id : (z-1+s^2)^2 - s^2*(1+s^2) = (3-2*z)*(1-s^2) := by
      nlinarith only [hz2]
    have hp := mul_nonneg (show 0 ≤ 3-2*z by linarith)
      (show 0 ≤ 1-s^2 by nlinarith)
    nlinarith only [id,hp,mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
  have h3 : s*(2*D-(1-s)) ≤ z-1+s^2 := by
    by_contra! h
    nlinarith only [h2,mul_pos (sub_pos.mpr h)
      (show 0 < s*(2*D-(1-s))+(z-1+s^2) by linarith [sq_nonneg s])]
  linarith

/-- r,e,h are counts divided by l^3. P is the probability of using two
blocks in the normalized union. delta = 1/l. -/
theorem three (r e h P delta z : ℝ) (hz : 1 ≤ z) (hz2 : z^2 = 2)
    (bound : 3*P+delta ≤ z)
    (exchange : 2*(5/9-delta/3+2*(6*h/27)) ≤ 2*P+5*(6*r/27)+9*(2*e/27)) :
    5-3*z ≤ 5*r+3*e-4*h ∧ 3/4 < 5*r+3*e-4*h := by
  have hu : z < 17/12 := by nlinarith
  constructor <;> linarith

theorem whole (r h P delta z : ℝ) (hz : 1 ≤ z) (hz2 : z^2 = 2)
    (bound : 3*P+delta ≤ z) (density : 5/9-delta/3 ≤ 6*(h+r)/27+P)
    (clone : 2*h ≤ r) :
    5/3-z ≤ r ∧ 1/4 < r := by
  have hu : z < 17/12 := by nlinarith
  constructor <;> linarith
#print axioms distinct
#print axioms three
#print axioms whole
end Diagonal
