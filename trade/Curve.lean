import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact restriction of the split-density polynomial to a line. -/
namespace Trade
def bonus (x y z r s u : ℝ) :=
  x^2 * (r+y-x) + y^2 * (s+z-y) + z^2 * (u+x-z)

/-- Difference from the neutral base. A, Q and B are the normalized
linear, quadratic and cubic forms of the original symmetric table. -/
noncomputable def gain (A Q B t r s u h : ℝ) :=
  3*h*A + 3*h^2*Q + h^3*B +
    3 * bonus (t+h*r/3) (t+h*s/3) (t+h*u/3) (h*r) (h*s) (h*u)

theorem average (A Q B t r s u h : ℝ) :
    gain A Q B t r s u h + gain A Q B t r s u (-h) =
    6*h^2*(Q+t/3*(r^2+s^2+u^2)+t/9*(r+s+u)^2) := by
  unfold gain bonus
  ring

/-- No first-order conservation hypothesis is needed for this bound. -/
theorem obstruction (A Q B t r s u h : ℝ) (ht : 0 ≤ t) (hh : 0 < h)
    (hp : gain A Q B t r s u h ≤ 0) (hm : gain A Q B t r s u (-h) ≤ 0) :
    Q + t/3*(r^2+s^2+u^2) ≤ 0 := by
  have h1 := add_nonpos hp hm
  rw [average] at h1
  have h2 : 0 < 6*h^2 := mul_pos (by norm_num) (pow_pos hh _)
  have h3 := nonpos_of_mul_nonpos_right h1 h2
  have h4 : 0 ≤ t/9*(r+s+u)^2 :=
    mul_nonneg (div_nonneg ht (by norm_num)) (sq_nonneg _)
  exact le_trans (le_add_of_nonneg_right h4) h3

/-- A feasible strict improvement for a fixed interior split in units of
1/11. No limiting argument or infinitesimal choice is required. -/
theorem interior : 0 < gain 0 (-20) 36 (9/10) 0 (-6) 6 (1/100) := by
  unfold gain bonus
  norm_num

#print axioms average
#print axioms obstruction
#print axioms interior
end Trade

namespace Trade
theorem pairDeficit (k b : ℝ) :
    3 * (k^2 + (2*k-1)^2 - (k+b)^2 - (2*k-1-b)^2) =
    6*b*(k-1-b) := by ring

/-- The signed B-weight of everything past the second run is S.
The first two runs have signs + and - after a global reversal if necessary. -/
theorem improvingRun (a c d S : ℝ) (ha : 0 < a)
    (hc : 0 < c) (hd : 0 < d) :
    a*(S-d) < 0 ∨ -(a*d + c*S) < 0 := by
  by_cases h : S < d
  · exact Or.inl (mul_neg_of_pos_of_neg ha (sub_neg.mpr h))
  · have hs : 0 < S := lt_of_lt_of_le hd (le_of_not_gt h)
    exact Or.inr (neg_neg_of_pos (add_pos (mul_pos ha hd) (mul_pos hc hs)))
#print axioms pairDeficit
#print axioms improvingRun
end Trade

namespace Trade
noncomputable def delta (A Q B t r s u a b c h : ℝ) :=
  gain A Q B t r s u h +
    3*((t+h*r/3)^2*a + (t+h*s/3)^2*b + (t+h*u/3)^2*c)

theorem finiteGap (A Q B t r s u a b c h gap : ℝ)
    (hp : delta A Q B t r s u a b c h ≤ gap)
    (hm : delta A Q B t r s u a b c (-h) ≤ gap) :
    3*h^2*(Q + t/3*(r^2+s^2+u^2) + t/9*(r+s+u)^2 +
      (a*r^2+b*s^2+c*u^2)/9) + 3*t^2*(a+b+c) ≤ gap := by
  unfold delta at hp hm
  linarith only [hp, hm, average A Q B t r s u h]
#print axioms finiteGap
end Trade
