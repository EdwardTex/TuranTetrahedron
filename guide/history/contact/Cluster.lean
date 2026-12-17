import Contact
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace Cluster
noncomputable section
open Finset

-- The cubic remainder of the mass transfer has absolute value at most 8.
theorem cluster {p d e a b c t r : ℝ} (n : 0 < t) (u : a ≤ r) (v : 0 ≤ c)
    (gain : 3*t*(d-e)+3*t^2*(b-2*a+c)-8*t^3 ≤ p) :
    b ≤ 2*r+(p+3*t*(e-d)+8*t^3)/(3*t^2) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [gain,mul_le_mul_of_nonneg_left u (sq_nonneg t),mul_nonneg (sq_nonneg t) v]

theorem mass {b s r e : ℝ}
    (lower : 5/9*s^3 ≤ 3*s^2*b+e) (upper : b ≤ 2*r+e) :
    (5/9*s-6*r)*s^2 ≤ (1+3*s^2)*e := by
  linarith only [lower,mul_le_mul_of_nonneg_left upper (sq_nonneg s)]

theorem good {r s bad : ℝ} (rn : 0 < r) (sn : 0 < s)
    (cost : bad*(s/2)*(24*r) ≤ 3*r*s^2) : bad ≤ s/4 := by
  by_contra! h
  linarith only [cost,mul_lt_mul_of_pos_right h (mul_pos rn sn)]

-- A and B are the two endpoint degrees on a retained pair, X,Y the
-- two internal degrees at the enlarged threshold. The price is arbitrary.
theorem pair {A B X Y t : ℝ} (na : 0 < A) (nb : 0 < B) (nt : 0 < t)
    (xa : A ≤ 2*X) (yb : B ≤ 2*Y) :
    1 ≤ t*X/B+Y/(t*A) := by
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (t*A-B),mul_le_mul_of_nonneg_left xa
    (mul_pos (pow_pos nt 2) na).le,mul_le_mul_of_nonneg_left yb nb.le]

-- For a fixed x, the retained row mass is at most B(x).
theorem row {t X B u : ℝ} (n : 0 ≤ X) (v : 0 ≤ t)
    (p : 0 ≤ u) (b : u ≤ B) :
    u*(t*X/B) ≤ t*X := by
  have h := mul_nonneg v n
  rcases (p.trans b).eq_or_lt with e|e
  · rw [← e,div_zero,mul_zero]
    exact h
  rw [← mul_div_assoc,div_le_iff₀ e]
  linarith only [mul_le_mul_of_nonneg_left b h]

theorem geometric {P X Y : ℝ} (xn : 0 ≤ X) (pn : 0 ≤ P) (yn : 0 ≤ Y)
    (h : ∀ t : ℝ, 0 < t → P ≤ 2*(t*X+Y/t)) :
    P^2 ≤ 16*X*Y := by
  by_cases b : 0 < P
  · by_cases c : 0 < Y
    · have e := h (4*Y/P) (by positivity)
      field_simp at e
      rw [le_div_iff₀ (by positivity)] at e
      apply le_of_mul_le_mul_left _ c
      linarith
    have z := le_antisymm (le_of_not_gt c) yn
    simp only [z,zero_div,add_zero] at h
    have v := h (P/(4*(X+1))) (by positivity)
    have a : 0 < X+1 := by positivity
    field_simp at v
    rw [le_div_iff₀ (by positivity)] at v
    linarith only [v,b,mul_nonneg b.le xn]
  have z := le_antisymm (le_of_not_gt b) pn

  -- nonnegativity of X is used also when P = 0
  subst P
  simp only [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) yn

theorem level {u v : ℝ} (n : 0 ≤ u) (p : 0 ≤ v) :
    5*u^3*v^2 ≤ 3*u^5+2*v^5 := by
  have hn : 0 ≤ 3*u^3+6*u^2*v+4*u*v^2+2*v^3 := by positivity
  linarith only [mul_nonneg (sq_nonneg (u-v)) hn]
#print axioms cluster
#print axioms mass
#print axioms good
#print axioms pair
#print axioms row
#print axioms geometric
#print axioms level
end
end Cluster
