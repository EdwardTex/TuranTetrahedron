import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TwinFlow
set_option maxHeartbeats 800000

-- u is the signed mean bit, h is the mass of later i, d the external signed sum.
theorem complete (u h d : ℝ) :
    h^2 * (1-u^2)/2 + h*u*d =
    h^2/2 + d^2/2 - (h*u-d)^2/2 := by ring

theorem clip (h d : ℝ) (hh : 0 ≤ h) :
    ∃ u : ℝ, -1 ≤ u ∧ u ≤ 1 ∧ (h*u-d)^2 = (max 0 (|d|-h))^2 := by
  by_cases hr : h < d
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    rw [abs_of_pos (by linarith : 0 < d), max_eq_right (by linarith : 0 ≤ d-h)]
    ring
  by_cases hl : d < -h
  · refine ⟨-1, le_rfl, by norm_num, ?_⟩
    rw [abs_of_neg (by linarith : d < 0), max_eq_right (by linarith : 0 ≤ -d-h)]
    ring
  rw [max_eq_left (by have ha : |d| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩; linarith : |d|-h ≤ 0)]
  by_cases hz : h = 0
  · exact ⟨0, by norm_num, by norm_num, by rw [show d = 0 by linarith, hz]; ring⟩
  have hp : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
  exact ⟨d/h, (le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith),
    by rw [mul_div_cancel₀ _ hz]; ring⟩

theorem strip (h d e r : ℝ) (he : 0 ≤ e) (hr : 0 < r) (hh : 0 ≤ h)
    (hd : |d| ≤ (1-r)*h + e) :
    max 0 (|d|-h) ≤ e ∧ (h*r ≥ e → max 0 (|d|-h) = 0) := by
  constructor
  · exact max_le he (by nlinarith)
  · intro t; exact max_eq_left (by nlinarith)

-- Centered coefficients 2Q-1.  At an extreme time the two diagonal
-- entries for letters 1 and 2 are 0 and b-a.
theorem endpoint (a b l r : ℝ) (ord : a ≤ b)
    (hl : l ≤ 0) (hr : r ≤ 0) (neg : b-a ≤ l+r) :
    a = b ∧ l = 0 ∧ r = 0 := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem middle (u v l r : ℝ) (hu : u ≤ 0) (hv : v ≤ 0)
    (hl : l ≤ 0) (hr : r ≤ 0) (ku : 0 ≤ 2*u) (kv : 0 ≤ 2*v)
    (neg : u+v ≤ l+r) :
    u = 0 ∧ v = 0 ∧ l = 0 ∧ r = 0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- Flatness of the conditional probability given the two states in 013.
theorem additive (val row col avg : ℝ) (mix : val+avg = row+col)
    (hrow : row = avg) (hcol : col = avg) : val = avg := by linarith

-- Costs of the two remaining faces when 012 and 123 are forced.
theorem joint (f g : ℝ) (h : f + g ≤ 1) : (2*f-1)+(2*g-1) ≤ 0 := by linarith

-- f,g are the centered 013 and 023 means with 0 before 3.
-- p,q correspond to 3 before 0.
theorem incompatible (x a P f g p q : ℝ)
    (hx : 0 < x) (ha : 0 < a)
    (d1 : 3*P = 3*x*a*(f+p))
    (d2 : 3*P = 3*x*a*(g+q) + 3*(-a^2 + 2*a*a - a^2))
    (forward : f+g ≤ 0) (backward : p+q ≤ 0) :
    P ≤ 0 := by
  have s : f+p+g+q ≤ 0 := by linarith
  have h := mul_nonpos_of_nonneg_of_nonpos (mul_pos hx ha).le s
  linarith
#print axioms complete
#print axioms clip
#print axioms strip
#print axioms endpoint
#print axioms middle
#print axioms additive
#print axioms joint
#print axioms incompatible
end TwinFlow
