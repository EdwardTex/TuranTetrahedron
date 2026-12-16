import Outer
noncomputable section
namespace Tide.Center
set_option maxHeartbeats 2000000
lemma bendSharp (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hx : 0 ≤ diff a b c d m)
    (hh : b+c ≤ 3/2) :
    let s := 12/5*diff a b c d m;
    -5/24 ≤ mass m^2 * second a b c d (m+mass m*s/3) := by
  dsimp only
  generalize eq : m+mass m*(12/5*diff a b c d m)/3 = r
  have hn : 0 ≤ 1-m := by linarith
  have ht : 0 ≤ mass m := by unfold mass; positivity
  have hr : m ≤ r := by linarith only [eq,mul_nonneg ht hx]
  have hu : r ≤ 1 := by
    have z := mul_le_mul_of_nonneg_left
      (validStep a b c d m ha hb hc hb' hc' hd' hm hm') hn
    unfold mass at eq
    linarith only [z,eq,hm']
  have h0 := mul_nonneg (sub_nonneg.mpr hu) ha
  have h3 := mul_nonneg (hm.trans hr) hd
  have down (x : ℝ) (h : -second a b c d r ≤ x) (k : mass m^2*x ≤ 5/24) :
      -5/24 ≤ mass m^2*second a b c d r := by
    linarith only [k,mul_le_mul_of_nonneg_left h (sq_nonneg (mass m))]
  by_cases dir : c ≤ b
  · have z : -second a b c d r ≤ (2-3*m)*b+(3*m-1)*c := by
      unfold second
      linarith only [h0,h3,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr dir)]
    by_cases l : m ≤ 1/3
    · apply down _ _ (left m hm hm')
      linarith only [z,mul_nonneg (show 0 ≤ 2-3*m by linarith) (sub_nonneg.mpr hb'),
        mul_nonneg hc (show 0 ≤ 1-3*m by linarith)]
    by_cases k : m ≤ 1/2
    · apply down _ _ (half m hm hm')
      linarith only [z,mul_nonneg (show 0 ≤ 3*m-1 by linarith) (sub_nonneg.mpr hh),
        mul_nonneg (show 0 ≤ 3-6*m by linarith) (sub_nonneg.mpr hb')]
    · refine down (3/4) ?_ ?_
      · linarith only [z,hh,mul_nonneg (show 0 ≤ 3*m-3/2 by linarith) (sub_nonneg.mpr dir)]
      · unfold mass; linarith only [central m hm hm']
  have he : 0 ≤ c-b := by linarith
  have hep : c-b ≤ 1 := by linarith
  by_cases small : m ≤ 1/3
  · have hru : r ≤ 2/3 := by
      have e := mul_le_mul_of_nonneg_left
        (validStep a b c d m ha hb hc hb' hc' hd' hm hm') hn
      unfold mass at eq
      linarith only [eq,e,small,hm]
    refine down 1 ?_ ?_
    · unfold second
      linarith only [h0,h3,hc',mul_nonneg he (show 0 ≤ 2-3*r by linarith)]
    · linarith only [left m hm hm',mul_nonneg (sq_nonneg (mass m)) (show 0 ≤ 1-3*m by linarith)]
  rcases eq_or_lt_of_le hm' with e|strict
  · rw [e]; norm_num [mass]
  have core : -second a b c d r ≤ cost m b (c-b) := by
    let v := (1-2*m)*b+m*(2-3*m)*(c-b)+m^2*d
    have hv : diff a b c d m ≤ mass m * v := by
      unfold diff v
      linarith only [mul_nonneg ht (mul_nonneg ha (sq_nonneg (1-m)))]
    have hm0 : 0 < m := by linarith
    have hv' : 0 ≤ v := by
      exact nonneg_of_mul_nonneg_right (hx.trans hv)
        (show 0 < mass m by unfold mass; have hh0 := sub_pos.mpr strict; positivity)
    have ht2 : mass m^2 ≤ 1/4 := by unfold mass; linarith only [central m hm hm']
    have rr : 3*(r-m) ≤ 3/5*v := by
      unfold v at hv hv' ⊢
      linarith only [eq,mul_le_mul_of_nonneg_left hv ht,mul_le_mul_of_nonneg_right ht2 hv']
    have rr' := mul_le_mul_of_nonneg_right rr he
    unfold v at rr'
    unfold second cost
    linarith only [h0,rr',mul_nonneg (sub_nonneg.mpr hr) hd,
      mul_le_mul_of_nonneg_left hep (mul_nonneg (sq_nonneg m) hd),
      mul_nonneg (mul_nonneg hm hn) hd,mul_nonneg hm hd]
  by_cases big : m ≤ 2/3
  · exact down _ core (ceiling m b (c-b) (by linarith) big he hep (by linarith) (by linarith))
  · have e : (1-2*m)*b+m*(2-3*m)*(c-b) ≤ 0 := by
      linarith only [mul_nonneg (show 0 ≤ 2*m-1 by linarith) hb,
        mul_nonneg (mul_nonneg hm (show 0 ≤ 3*m-2 by linarith)) he]
    refine down (2-3*(1-m)) ?_ ?_
    · unfold cost at core
      linarith only [core,hc',mul_nonpos_of_nonpos_of_nonneg e he,
        mul_nonneg (show 0 ≤ 3*m-2 by linarith) (sub_nonneg.mpr hep)]
    · unfold mass
      have z := left (1-m) hn (by linarith)
      unfold mass at z; linarith only [z]

theorem linearSharp (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (h : 0 ≤ diff a b c d m)
    (hh : 2*(b+c)*(m^2*(1-m)^2) ≤ 3*(m^2*(1-m)^2)) :
    18/5*(diff a b c d m)^2 ≤
    curve a b c d (m+mass m*(12/5*diff a b c d m)) - curve a b c d m := by
  rcases eq_or_lt_of_le hm with e|e
  · rw [← e]; norm_num [curve,diff,mass]
  rcases eq_or_lt_of_le hm' with l|l
  · rw [l]; norm_num [curve,diff,mass]
  have cl : b+c ≤ 3/2 := by
    have hn := sub_pos.mpr l
    linarith only [le_of_mul_le_mul_right hh (show 0 < m^2*(1-m)^2 by positivity)]
  let s := 12/5*diff a b c d m
  have q : -5/24 ≤ mass m^2 * second a b c d (m+mass m*s/3) :=
    bendSharp a b c d m ha hb hc hd hb' hc' hd' hm hm' h cl
  have r : curve a b c d (m+mass m*s)-curve a b c d m =
    3*s*diff a b c d m + 3*s^2*((mass m)^2 * second a b c d (m+mass m*s/3)) := by
    unfold curve second mass diff
    unfold mass
    ring
  rw [show 12/5*diff a b c d m = s from rfl,r]
  have v := mul_le_mul_of_nonneg_left q (sq_nonneg s)
  unfold s at *
  linarith only [v]
#print axioms linearSharp
end Tide.Center
