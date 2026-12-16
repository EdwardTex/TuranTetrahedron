import Transfer
/-! Scalar inequalities for a randomized improvement step. -/
namespace Tide.Drift

theorem linear (s x b c D g : ℝ)
    (hs : 0 ≤ s) (hu : s ≤ 1) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (hD : D ≤ 2) (hg : 0 ≤ g)
    (step : 3*(s/8)*x + 3*(s/8)^2*b + (s/8)^3*c ≤ D*g) :
    3/16*s*x - s^2/32 ≤ g := by
  have r := mul_nonneg (sub_nonneg.mpr hD) hg
  have t := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hu)
  have v := mul_nonneg (sq_nonneg s) (show 0 ≤ b+1 by linarith)
  have u := mul_nonneg (pow_nonneg hs 3) (show 0 ≤ c+1 by linarith)
  linarith only [r,t,v,u,step,sq_nonneg s]

theorem curvature (s x a c d e g h : ℝ)
    (hs : 0 ≤ s) (hu : s ≤ 1) (hd : d ≤ 27/8) (he : e ≤ 27/8)
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (plus : 3/2*a + 3/4*x + c/8 ≤ d*g)
    (minus : -(3/2)*a + 3/4*x - c/8 ≤ e*h) :
    3/16*s*x - s^2/32 ≤ (g+h)/2 := by
  have t : 4/9*x ≤ g+h := by
    linarith only [plus,minus,mul_nonneg (sub_nonneg.mpr hd) hg,
      mul_nonneg (sub_nonneg.mpr he) hh]
  by_cases hp : 0 ≤ x
  · linarith only [hp, t, mul_le_of_le_one_left hp hu,sq_nonneg s]
  · linarith only [hg,hh,mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge hp),sq_nonneg s]

theorem selector (s x d g : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1)
    (hd : d ≤ 1) (hg : 0 ≤ g) (step : x ≤ d*g) :
    3/16*s*x - s^2/32 ≤ g := by
  have t : x ≤ g := step.trans (mul_le_of_le_one_left hg hd)
  linarith only [hg,mul_le_mul_of_nonneg_left t hs,mul_le_of_le_one_left hg hu,sq_nonneg s]

theorem average {I : Type} [Fintype I] (p x g : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (s : ℝ) (hs : 0 ≤ s) (target : s ≤ ∑ i, p i * x i)
    (step : ∀ i, 3/16*s*x i - s^2/32 ≤ g i) :
    5/32*s^2 ≤ ∑ i, p i * g i := by
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (step i) (hp i))
  simp only [mul_sub, mul_left_comm (p _) (3/16*s), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, h1] at h
  linarith only [h, mul_le_mul_of_nonneg_left target hs]
#print axioms linear
#print axioms curvature
#print axioms selector
#print axioms average
end Tide.Drift

namespace Tide.Drift
theorem bestProbability (p : ℝ) (hp : 0 ≤ p) :
    4/9 - 3*p^2*(1-p) = (3*p+1)*(p-2/3)^2 ∧ 3*p^2*(1-p) ≤ 4/9 := by
  have he : 4/9 - 3*p^2*(1-p) = (3*p+1)*(p-2/3)^2 := by ring
  exact ⟨he, sub_nonneg.mp (he.symm ▸ (show 0 ≤ (3*p+1)*(p-2/3)^2 by positivity))⟩
#print axioms bestProbability
end Tide.Drift
