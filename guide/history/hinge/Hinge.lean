import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Hinge
set_option maxHeartbeats 1800000

-- A quadruple of W positions: M is the average of six common neighbourhood
-- masses. P is the average of six sums of endpoint prices.
lemma aggregate {M P tau : ℝ} (h : tau ≤ 2*P)
    (k : (6*M)^2 ≤ 14*tau) : 9*M^2 ≤ 7*P := by linarith
lemma uniform {M P : ℝ} (h : 9*M^2 ≤ 7*P) :
    2/9 ≤ 1-2*M+P := by
  linarith only [h,sq_nonneg (9*M-7)]

lemma point {m p : ℝ} (hp : m^2 ≤ p) :
    12/5*max (m-1) 0 ≤ p-4*m/5+4/25 := by
  rcases le_total m 1 with h|h
  · rw [max_eq_right (by linarith : m-1 ≤ 0)]
    linarith only [hp,sq_nonneg (m-2/5)]
  · rw [max_eq_left (by linarith : 0 ≤ m-1)]
    linarith only [hp,sq_nonneg (m-8/5)]
lemma far {M P Q : ℝ} (h : 9*M^2 ≤ 7*P)
    (hq : 12/5*Q ≤ P-4*M/5+4/25) : 1/135 ≤ 1-2*M+P-Q := by
  linarith only [h,hq,sq_nonneg (9*M-10)]
lemma interpolate {h M P Q : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1/2) (hc : 9*M^2 ≤ 7*P)
    (hq : 12/5*Q ≤ P-4*M/5+4/25) :
    2/9*(1-2*h) ≤ 1-2*M+P-2*h*Q := by
  linarith only [mul_le_mul_of_nonneg_left (uniform hc) (show 0 ≤ 1-2*h by linarith),
    mul_le_mul_of_nonneg_left (far hc hq) h0,h0]

lemma gap {s a m p : ℝ} (hm : m ≤ a) (hp : m^2 ≤ p) :
    0 ≤ s^2-2*s*m+p-(max (s-a) 0)^2 := by
  rcases le_total s a with h|h
  · rw [max_eq_right (by linarith : s-a ≤ 0)]
    linarith only [hp,sq_nonneg (s-m)]
  · rw [max_eq_left (by linarith : 0 ≤ s-a)]
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 2*s-a-m by linarith)]

lemma row {s a m p h g : ℝ} (ha : 1 ≤ a) (hs : 1 ≤ s) (hh : s ≤ 1+h)
    (hg : 0 ≤ g) (he : 2*s*g = s^2-2*s*m+p-(max (s-a) 0)^2) :
    1-2*m+p-2*h*max (m-1) 0 ≤ 2*(1+h)*g := by
  have k : (max (s-a) 0)^2 ≤ (s-1)^2 := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith))
  linarith only [he,k,mul_le_mul_of_nonneg_right hh hg,
    mul_le_mul_of_nonneg_left (le_max_left (m-1) (0:ℝ)) (sub_nonneg.mpr hs),
    mul_nonneg (show 0 ≤ h-(s-1) by linarith) (le_max_right (m-1) (0:ℝ))]

lemma quad {h g M P Q : ℝ} (h0 : 0 ≤ h) (hg : 0 ≤ g)
    (h1 : 1-2*M+P-2*h*Q ≤ 2*(1+h)*g)
    (hc : 9*M^2 ≤ 7*P) (hq : 12/5*Q ≤ P-4*M/5+4/25) :
    1/9-h/(3*(1+h)) ≤ g := by
  have hh : 0 < 3*(1+h) := by linarith
  rw [sub_le_comm,le_div_iff₀ hh]
  all_goals
    rcases le_total h (1/2) with he|he
    · linarith only [interpolate h0 he hc hq,h1]
    · linarith only [mul_nonneg h0 hg,hg,he]

lemma allowed {eta q : ℝ} (he : eta ≤ 1/84) (hq : q ≤ eta) :
    7/12 ≤ 1/2+1/9-4*eta/3-q := by linarith
#print axioms aggregate
#print axioms uniform
#print axioms point
#print axioms far
#print axioms interpolate
#print axioms gap
#print axioms row
#print axioms quad
#print axioms allowed
end Hinge
