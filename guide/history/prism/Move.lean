import Cycle
namespace Prism
open Finset
set_option maxHeartbeats 2500000
noncomputable section

lemma shrink {h z L t : ℝ} (hh : 0 ≤ h) (hL : h ≤ L) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (htL : t*L ≤ 1) (htz : t*z ≤ L) :
    (1-t*L)*t*(h*z) ≤ L*(h - (1-t*h)*max (h-t*z) 0 - t*h^2) := by
  have h1 : 0 ≤ 1-t*L := by linarith
  have h2 : 1-t*L ≤ 1-t*h := by nlinarith
  have h3 : t*(h*z) ≤ L*(h - max (h-t*z) 0) := by
    rcases le_total (h-t*z) 0 with a|a
    · rw [max_eq_right a]; nlinarith [mul_le_mul_of_nonneg_left htz hh]
    rw [max_eq_left a]
    linarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg ht hz)]
  have h4 : 0 ≤ L*(h - max (h-t*z) 0) :=
    le_trans (by positivity : 0 ≤ t*(h*z)) h3
  linarith only [mul_le_mul h3 h2 h1 h4]

lemma slope {L A B V : ℝ} (hl : 0 < L) (hb : 0 ≤ B) (hab : B ≤ A)
    (steps : ∀ t : ℝ, 0 < t → t*L ≤ 1 →
      L*V+(1-t*L)*A*(A-B) ≤ L^2*A) :
    L*V ≤ L^2*A - A*(A-B) := by
  by_contra! h
  let g := L*V + A*(A-B) - L^2*A
  have hg : 0 < g := by unfold g;linarith
  let d := L*A*(A-B)
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hl.le (hb.trans hab)) (sub_nonneg.mpr hab)
  let t := min (1/L) (g/(d+1))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t*L ≤ 1 := (le_div_iff₀ hl).mp (min_le_left _ _)
  have ht2 : t*(d+1) ≤ g := (le_div_iff₀ (by positivity : 0 < d+1)).mp (min_le_right _ _)
  have k := steps t ht ht1
  unfold g d at ht2
  linarith only [ht2,k,ht]

theorem reduce {I : Type} (S : Finset I) (w h z : I → ℝ)
    {L A B : ℝ} (hl : 0 < L) (hb : 0 ≤ B) (hab : B ≤ A) (ha : A ≤ L^2)
    (hw : ∀ i ∈ S,0 ≤ w i)
    (hh : ∀ i ∈ S, 0 ≤ h i ∧ h i ≤ L) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ A)
    (cross : A*(A-B) ≤ ∑ i ∈ S,w i*(h i*z i))
    (optimal : ∀ t : ℝ, 0 < t → t*L ≤ 1 →
      (L-t*A)^2 - 2*(∑ i ∈ S,w i*((1-t*h i)*max (h i-t*z i) 0)) ≤
      L^2 - 2*(∑ i ∈ S,w i*h i)) :
    L*(∑ i ∈ S,w i*(h i)^2) ≤ L^2*A - A*(A-B) := by
  apply slope hl hb hab
  intro t ht ht1
  have e : (1-t*L)*t*(A*(A-B)) ≤ L*((∑ i ∈ S,w i*h i) -
      (∑ i ∈ S,w i*((1-t*h i)*max (h i-t*z i) 0)) - t*(∑ i ∈ S,w i*(h i)^2)) := by
    apply le_trans (mul_le_mul_of_nonneg_left cross (mul_nonneg (sub_nonneg.mpr ht1) ht.le))
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    have tz : t*z i ≤ L := by
      linarith only [mul_le_mul_of_nonneg_left ((hz i hi).2.trans ha) ht.le,
        mul_le_mul_of_nonneg_right ht1 hl.le]
    linarith only [mul_le_mul_of_nonneg_left
      (shrink (hh i hi).1 (hh i hi).2 (hz i hi).1 ht.le ht1 tz) (hw i hi)]
  apply le_of_mul_le_mul_left _ ht
  linarith only [e,mul_le_mul_of_nonneg_left (optimal t ht ht1) hl.le,
    mul_nonneg hl.le (sq_nonneg (t*A))]
#print axioms shrink
#print axioms slope
#print axioms reduce
end
end Prism

namespace Prism
set_option maxHeartbeats 2000000
theorem improve {L A H V D c : ℝ} (hl : 0 < L) (ha : 0 ≤ A) (hh : A ≤ H)
    (hp : 2*H ≤ L^2) (move : L*V ≤ L^2*A - A^2)
    (cover : L^3/3 ≤ V+2*D) (hc : 0 ≤ c) (he : 6*D ≤ c^3) :
    L^2-2*H ≤ c^2 := by
  have h0 := ha.trans hh
  have m : L*V ≤ L^2*H-H^2 := by
    linarith only [move,mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ L^2-H-A)]
  have k : (L^2-H)^3 ≤ (L*c)^3 := by
    linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg L),
      mul_le_mul_of_nonneg_left cover (pow_nonneg hl.le 3),
      mul_le_mul_of_nonneg_left he (pow_nonneg hl.le 3),pow_nonneg h0 3]
  have q : L^2-H ≤ L*c := by
    by_contra! h
    exact (not_lt.mpr k) (pow_lt_pow_left₀ h (mul_nonneg hl.le hc) (by decide))
  have r := pow_le_pow_left₀ (by linarith : 0 ≤ L^2-H) q 2
  apply le_of_mul_le_mul_left _ (pow_pos hl 2)
  linarith only [r,sq_nonneg H]
#print axioms improve
end Prism
