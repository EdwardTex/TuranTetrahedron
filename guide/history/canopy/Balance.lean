import Sharp
namespace Canopy
noncomputable section
open Finset Sharp
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

-- A contact that uses x cannot belong to the common part of the
-- two trimmed extension sets. The residual price is still sufficient.
lemma allowance {s t m m' b d : ℝ} (_hs : 0 < s) (_ht : 0 < t)
    (_hm : m ≤ s) (_hm' : m' ≤ t) (hb : b ≤ m') (hd : b+d ≤ m) :
    min (s-m) (t-m') + b ≤ min (s-d) t := by
  exact le_min (by linarith [min_le_left (s-m) (t-m')])
    (by linarith [min_le_right (s-m) (t-m')])

theorem price {s t m m' b d c h : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hm : m ≤ s) (hm' : m' ≤ t) (hb : b ≤ m') (hd : b+d ≤ m)
    (hh : 0 < h) (hh' : h ≤ t) (hc : 0 ≤ c) (_hd' : 0 ≤ d) (hb' : 0 ≤ b) :
    c * (min (s-m) (t-m')+b) / (s*t) + c*d/(s*h) ≤ c/h := by
  have k := allowance hs ht hm hm' hb hd
  have w := add_nonneg (le_min (sub_nonneg.mpr hm) (sub_nonneg.mpr hm')) hb'
  have m1 := mul_le_mul_of_nonneg_right (le_trans k (min_le_left _ _)) ht.le
  have m2 := mul_le_mul_of_nonneg_left hh' w
  have g : c*(min (s-m) (t-m')+b) / (s*t) ≤ c*(s-d)/(s*h) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (m2.trans m1) (mul_nonneg hc hs.le)]
  apply le_trans (add_le_add_right g _)
  rw [←add_div, ←mul_add,sub_add_cancel]
  rw [mul_comm s h, mul_div_mul_right _ _ hs.ne']
theorem trim {s m P : ℝ} (h : m^2 ≤ P) :
    (max (s-m) 0)^2 + (max (m-s) 0)^2 + 2*s*m ≤ s^2 + P := by
  rcases le_total m s with a|a
  · rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a)]
    linarith
  rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr a)]
  linarith
variable {E K : Type} [DecidableEq E]
def g (S : Finset E) (q : E → ℝ) (A : K → E → ℝ) (x : K) :=
  (∑ e ∈ S, q e*A x e)/2

lemma common (S : Finset E) (T : Finset K) (q : E → ℝ) (A : K → E → ℝ)
    (w : K → ℝ) :
    (∑ e ∈ S, ∑ j ∈ S, q e*q j*(∑ x ∈ T,w x*(A x e*A x j))) =
    4*(∑ x ∈ T,w x*(g S q A x)^2) := by
  unfold g
  simp only [mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [div_pow,sq (∑ e ∈ S,q e*A x e),sum_mul]
  simp only [mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro j _
  ring

theorem split (S : Finset E) (T : Finset K) (q : E → ℝ) (A : K → E → ℝ)
    (w : K → ℝ) (s m : E → ℝ)
    (mass : ∀ e ∈ S, m e = ∑ x ∈ T,w x*A x e) :
    (∑ e ∈ S, q e*s e) = (∑ e ∈ S,q e*(s e-m e)) +
        2*(∑ x ∈ T,w x*g S q A x) := by
  have k : (∑ e ∈ S,q e*m e) = 2*(∑ x ∈ T,w x*g S q A x) := by
    apply Eq.trans (b := ∑ e ∈ S,∑ x ∈ T,w x*(q e*A x e))
    · apply sum_congr rfl
      intro e he
      rw [mass e he,mul_sum]
      exact sum_congr rfl fun x _ => by ring
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro x _
    unfold g
    rw [← mul_sum]
    ring
  simp only [mul_sub,sum_sub_distrib]
  linarith

-- The whole joint estimate, given the local cost bound.
theorem aggregate (S : Finset E) (T : Finset K) (q : E → ℝ)
    (A : K → E → ℝ) (w f : K → ℝ) (s m : E → ℝ) (y J err : ℝ)
    (mass : ∀ e ∈ S,m e = ∑ x ∈ T,w x*A x e)
    (hq : ∀ i, 0 ≤ q i) (hm : ∀ e ∈ S,m e ≤ s e) (hy : 0 ≤ y)
    (pay : energy S q (fun e => s e-m e) + 2*(∑ e ∈ S,q e*(s e-m e)^2)
        +4*(∑ x ∈ T,w x*(f x+g S q A x)^2) ≤ 4*(J+err)) :
    y*((∑ e ∈ S,q e*s e) + 2*(∑ x ∈ T,w x*f x)) - J +
      (∑ x ∈ T,w x*(f x+g S q A x-y)^2) ≤
      (∑ x ∈ T,w x)*y^2 + y^3/3 + err := by
  let h := fun e => s e-m e
  let C := (energy S q h + 2*(∑ e ∈ S,q e*h e^2))/4
  have l := mainEstimate S q h 0 y C (le_refl _) hq
    (fun e he => sub_nonneg.mpr (hm e he)) (by
      simp only [sub_zero]
      have e : (∑ i ∈ S,q i*max (h i) 0 ^ 2) = ∑ i ∈ S,q i*h i^2 := by
        apply sum_congr rfl
        intro i hi
        rw [max_eq_left (show 0 ≤ h i from sub_nonneg.mpr (hm i hi))]
      rw [e];unfold C;linarith)
  simp only [budget,max_eq_left hy,zero_mul,zero_add] at l
  have r : (∑ x ∈ T,w x*(f x+g S q A x-y)^2) =
      (∑ x ∈ T,w x*(f x+g S q A x)^2) -
      2*y*((∑ x ∈ T,w x*f x)+(∑ x ∈ T,w x*g S q A x)) +
      (∑ x ∈ T,w x)*y^2 := by
    rw [←sum_add_distrib,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [r,split S T q A w s m mass]
  unfold C h at l
  linarith only [l,pay]
#print axioms allowance
#print axioms price
#print axioms trim
#print axioms common
#print axioms split
#print axioms aggregate
end
end Canopy
