import Hinge
namespace Envelope
set_option maxHeartbeats 2200000

noncomputable def excess (u a t q : ℝ) :=
  if q ≤ u ∧ u ≤ q+t-a then 2*q*(q+t-a-u) else 0
lemma nonneg {u a t q : ℝ} (hq : 0 ≤ q) : 0 ≤ excess u a t q := by
  unfold excess
  split
  · next h => exact mul_nonneg (by positivity) (sub_nonneg.mpr h.2)
  · exact le_rfl

lemma pay {s u a t q m : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 1 ≤ t)
    (hm : m ≤ a) (he : 2*q*t = 1) :
    2*u*s-(s-m)^2-min 1 (2*q*s) ≤
    max (u^2+2*a*u-1) 0 + excess u a t q := by
  have hq : 0 ≤ q := by
    by_contra! h
    have := mul_neg_of_neg_of_pos (show 2*q < 0 by linarith) (show 0 < t by linarith)
    linarith
  have n : 0 ≤ excess u a t q := nonneg hq
  have h1 := le_max_left (u^2+2*a*u-1) (0:ℝ)
  have h2 := le_max_right (u^2+2*a*u-1) (0:ℝ)
  rcases le_total t s with h|h
  · rw [min_eq_left (by linarith [mul_nonneg hq (sub_nonneg.mpr h)] : 1 ≤ 2*q*s)]
    linarith only [h1,n,sq_nonneg (s-m-u),mul_nonneg hu (sub_nonneg.mpr hm)]
  rw [min_eq_right (by linarith [mul_nonneg hq (sub_nonneg.mpr h)] : 2*q*s ≤ 1)]
  rcases le_total u q with hx|hx
  · linarith only [h2,n,sq_nonneg (s-m),mul_nonneg hs (sub_nonneg.mpr hx)]
  rcases le_total u (q+t-a) with hy|hy
  · unfold excess
    rw [if_pos ⟨hx,hy⟩]
    linarith only [h1,he,sq_nonneg (s-m-(u-q)),sq_nonneg q,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]
  · linarith only [h1,n,he,sq_nonneg (s-m-(u-q)),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm),
      mul_nonneg hq (sub_nonneg.mpr hy),sq_nonneg q]

lemma triangle (d q : ℝ) :
    2*q*((q+d)*((q+d)-q)-((q+d)^2-q^2)/2)=q*d^2 := by ring

lemma replace {u a s m : ℝ} (hu : 0 ≤ u) (hm : m ≤ a) :
    2*u*s-(s-m)^2 ≤ max (u^2+2*a*u-1) 0 + 1 := by
  linarith only [le_max_left (u^2+2*a*u-1) (0:ℝ),
    mul_nonneg hu (sub_nonneg.mpr hm),sq_nonneg (s-m-u)]
#print axioms nonneg
#print axioms pay
#print axioms triangle
#print axioms replace
end Envelope
