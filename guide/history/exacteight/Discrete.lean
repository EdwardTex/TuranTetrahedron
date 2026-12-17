import Tariff
open Tariff
namespace ExactEight
set_option maxHeartbeats 2200000
theorem shift (p : Plan) {m U q v H t e l : ℝ} (hp : p.b ≤ 1) (hH : 0 ≤ H)
    (hr : 2*p.r*L p.x = H*(p.b^2+p.b*p.x+p.x^2))
    (hq : 2*q+p.r*e+e^2/4-l ≤ p.x^2+2*p.r*(p.b-p.x))
    (hv : H*p.b^3 ≤ v) (hU : 0 ≤ U)
    (hu : m^2-e*m ≤ 2*q+U)
    (hf : v ≤ H*m^3 + L m*(2*q+U-(m^2-e*m))) (ht : 0 ≤ t)
    (he : 0 ≤ e) (hl : 0 ≤ l) :
    t*m ≤ t*(t+e)/2 + (U+l)/2 + p.fee t := by
  have hl' := mul_nonneg p.hr he
  have h2 : (m-e/2)^2-p.x^2-2*p.r*(p.b-p.x) ≤ U+l := by linarith
  have h1 : p.x ≤ m-e/2 → (m-e/2)^2-p.x^2-2*p.r*(m-e/2-p.x) ≤ U+l := by
    intro h
    have h0 : p.x ≤ m := by linarith
    have hh := chord (q:=(p.x^2+2*p.r*(p.b-p.x))/2)
      (U:=2*q+U+e*m-(p.x^2+2*p.r*(p.b-p.x))) p hp hH hr
      (by linarith) hv h0 (by linarith) (by linarith only [hf])
    linarith
  linarith only [p.transfer ht (add_nonneg hU hl) h1 h2]

theorem rounding {r e : ℝ} : r*e + e^2/4 - e^2 ≤ r^2/3 := by
  linarith [sq_nonneg (2*r-3*e)]

theorem deficit {g w e A : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) (he : 0 ≤ e)
    (ha : w ≤ A) :
    w*g ≤ max (w^2-4*e*w) 0/4 + g^2-(max (g-A/2) 0)^2+4*e*g := by
  have h0 := le_max_left (w^2-4*e*w) (0:ℝ)
  have h1 := le_max_right (w^2-4*e*w) (0:ℝ)
  rcases le_total w (4*e) with h|h
  · have h2 : (max (g-A/2) 0)^2 ≤ g^2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hg) _
    linarith [mul_le_mul_of_nonneg_right h hg]
  have h2 : (max (g-A/2) 0)^2 ≤ (g-(w-4*e)/2)^2 := by
    rcases le_total g (A/2) with t|t
    · rw [max_eq_right (by linarith : g-A/2 ≤ 0)]
      nlinarith [sq_nonneg (g-(w-4*e)/2)]
    rw [max_eq_left (by linarith : 0 ≤ g-A/2)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith [mul_nonneg he (sub_nonneg.mpr h)]

theorem discreteCharge {w g : ℝ} (_hw : 0 ≤ w) (hg : 0 ≤ g) :
    w*g ≤ max (w^2-4*w) 0/4 + 4*g+(max (g-1) 0)^2 := by
  have h0 := le_max_left (w^2-4*w) (0:ℝ)
  have h1 := le_max_right (w^2-4*w) (0:ℝ)
  rcases le_total w 4 with h|h
  · linarith [mul_le_mul_of_nonneg_right h hg,sq_nonneg (max (g-1) 0)]
  rcases le_total g 1 with t|t
  · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t),
      sq_nonneg (w-4),sq_nonneg (max (g-1) 0)]
  rw [max_eq_left (sub_nonneg.mpr t)]
  linarith [sq_nonneg (w-2*g-2)]

theorem highGain {T m U q : ℤ} (h : m*(m-1) ≤ 2*q+U) :
    T*(2*m-T-1)-U ≤ 2*q := by
  have e : 0 ≤ (m-T)*(m-T-1) := by
    rcases le_or_gt m T with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  linarith

theorem removeMax {e T A B W W' J J' U U' D D' : ℝ}
    (hw : W=W'+T*(T-1)/2+2*A+B)
    (hj : J=J'+A) (hu : U ≥ U'+e-A-B)
    (hd : D=4*(e+T)+2*W-2*J+2*U)
    (hd' : D'=4*e+2*W'-2*J'+2*U') :
    D-3*(e+T)-T^2 ≥ D'-3*e+2*e := by linarith

theorem total {a b c D Q R H M V K P Z : ℝ} (hb : 0 < b) (hc : 0 < c)
    (ha : a ≤ b+1) (hbc : b ≤ c+2) (hr : 0 ≤ R) (hq : 0 ≤ Q)
    (h : b*(H+M+V) ≤ b*D+b*P+(a-1)*R)
    (hk : c*K ≤ (b-2)*Q) (hz : Z=H+M+V+K-D-P-Q-R) :
    Z ≤ 0 := by
  have h1 : H+M+V ≤ D+P+R := by
    apply le_of_mul_le_mul_left _ hb
    linarith [mul_le_mul_of_nonneg_right ha hr]
  have h2 : K ≤ Q := by
    apply le_of_mul_le_mul_left _ hc
    linarith [mul_le_mul_of_nonneg_right hbc hq]
  linarith
#print axioms shift
#print axioms rounding
#print axioms deficit
#print axioms discreteCharge
#print axioms highGain
#print axioms removeMax
#print axioms total
end ExactEight
