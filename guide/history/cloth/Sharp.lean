import Base
namespace Cloth
/-- d is the mass of the receiving set, p the missing ordered mass within
the senders and q the mass of the bipartite relation. -/
theorem exact_price {d p q s : ℝ}
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (h : q^2 ≤ 4*s^3*d+d^2*p) :
    2*q-p-d^2 ≤ 3*s^2 := by
  by_cases e : 4*s ≤ 3*d
  · by_cases u : d = 0
    · subst d
      have hq : q ≤ 0 := by
        apply le_of_not_gt
        intro qpos
        linarith only [h,sq_pos_of_pos qpos]
      linarith [sq_nonneg s]
    · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero u)
      linarith only [h,sq_nonneg (q-d^2),mul_nonneg (sub_nonneg.mpr e)
        (show 0 ≤ d*s^2 by positivity)]
  · have z : 0 ≤ 6*s^2 - 2*d^2 := by nlinarith
    have sq : (2*q)^2 ≤ (d^2+3*s^2+p)^2 := by
      linarith only [h,mul_nonneg hp z,sq_nonneg p,
        mul_nonneg (sq_nonneg (d-s)) (show 0 ≤ d^2+2*d*s+9*s^2 by positivity)]
    apply le_of_not_gt
    intro no2
    have gt : d^2+3*s^2+p < 2*q := by linarith
    linarith only [sq,mul_pos (sub_pos.mpr gt)
      (show 0 < 2*q+(d^2+3*s^2+p) by linarith [sq_nonneg d,sq_nonneg s])]

theorem extreme (t : ℝ) :
    (2*(2*t*t)-0-t^2 = 3*t^2) ∧ (2*t*t)^2 = 4*t^3*t+t^2*0 ∧
    (4*t^3)^2*27 = (3*t^2)^3*16 := by
  refine ⟨?_,?_,?_⟩ <;> ring

theorem endpoint (u v d p q : ℝ) :
    (1-v^2-p)+(1-(1-d)^2)+(1-(1-u)^2) +
     2*((1-u)*(1-v) + v + q + (1-d)) =
    5-(u-v)^2+2*q-p-d^2 := by ring
theorem interior (u x y : ℝ) :
    (1-x^2)+(1-y^2)+(1-(1-u)^2) +
     2*((1-u)+x*(1-y)+y)=5-u^2-(x+y-1)^2 := by ring
#print axioms exact_price
theorem conjugate (l s : ℝ) (hl : 0 < l) (hs : 0 ≤ s) :
    3*s^2-l*(4*s^3) ≤ 1/(4*l^2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (2*l*s-1)) (show 0 ≤ 4*l*s+1 by positivity)]

theorem optimize_price {W u v p q s d l : ℝ}
    (hl : 0 < l) (hd : 0 ≤ d) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (budget : q^2 ≤ 4*s^3*d+d^2*p)
    (edge : W ≤ 5-(u-v)^2+2*q-p-d^2) :
    W-l*(4*s^3) ≤ 5+1/(4*l^2) := by
  linarith only [edge,exact_price hd hp hs budget,conjugate l s hl hs,sq_nonneg (u-v)]
theorem regularize {l F : ℝ} (hl : 1000000 ≤ l) (hf : 0 ≤ F)
    (h : (l*F)^3 ≤ 256^3*F^2) :
    l*F/2 ≤ 1/80000 ∧ 3/(1/80000) ≤ l := by
  constructor
  · by_cases a : F = 0
    · simp [a]
    have u : l*F*l^2 ≤ 256^3 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero a)
      linarith only [h]
    have t : 1000000^2 ≤ l^2 := by nlinarith
    have pos : 0 ≤ l := by linarith
    linarith only [u,mul_le_mul_of_nonneg_left t (mul_nonneg pos hf)]
  · linarith
theorem pivot {y x b c e : ℝ} (he : 0 < e) (hs : e ≤ 1/80000)
    (fail : y ≤ 300*e) (lo : 1-273*e ≤ x+y)
    (b0 : 1-y-136*e ≤ b) (c0 : 1-40*e ≤ c) :
    1-40*(50*e) ≤ x ∧ 1-10*(50*e) ≤ b ∧ 1 < x+c ∧
    300*(50*e) < c ∧ 50*e ≤ 1/1000 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
#print axioms optimize_price
#print axioms regularize
theorem mixed_cost {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    -4*x^3*t^3/9+x^2*z*t^2 ≤ 3*z^3/4 := by
  linarith only [mul_nonneg (sq_nonneg (2*x*t-3*z)) (show 0 ≤ 4*x*t+3*z by positivity)]
#print axioms mixed_cost
