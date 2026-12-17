import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Toll
set_option maxHeartbeats 3500000

theorem row {T m X h g : ℝ} (ht : 1 ≤ T) (hu : T ≤ 1+h)
    (hp : 0 ≤ g) (he : 2*T*g = T^2-2*T*m+X) :
    1-2*m+X-2*h*max (m-1) 0 ≤ 2*(1+h)*g := by
  rcases le_total m 1 with hl|hl
  · rw [max_eq_right (sub_nonpos.mpr hl)]
    linarith only [he,sq_nonneg (T-1),mul_le_mul_of_nonneg_right hu hp,
      mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl)]
  · rw [max_eq_left (sub_nonneg.mpr hl)]
    linarith only [he,sq_nonneg (T-1),mul_le_mul_of_nonneg_right hu hp,
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hl)]

theorem cut (m : ℝ) : max (m-1) 0 ≤ m^2/4 := by
  apply max_le <;> nlinarith [sq_nonneg (m-2)]

theorem gap {G P M H h : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ G)
    (hr : 1/2-M+P-h*H ≤ (1+h)*G)
    (ht : H ≤ P/2) (hj : 3*M^2 ≤ 5*P) :
    1/12-7*h/24 ≤ G := by
  rcases le_total (2/7 : ℝ) h with h1|h1
  · linarith
  have hp : 0 < 1-h/2 := by linarith
  have l : 1/2-M+(1-h/2)*3*M^2/5 ≤ (1+h)*G := by
    linarith only [hr,mul_le_mul_of_nonneg_left ht hh,mul_le_mul_of_nonneg_left hj hp.le]
  apply le_of_mul_le_mul_left _ (mul_pos hp (show 0 < 1+h by positivity))
  linarith only [mul_le_mul_of_nonneg_left l hp.le,
    sq_nonneg (6*(1-h/2)*M-5),mul_nonneg (sq_nonneg h) (show 0 ≤ 9-7*h by linarith)]

theorem twoPrices {h q g H f1 f2 w J : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hg : 0 ≤ g) (hl : 1/12-7*h/24 ≤ g)
    (hp : 1/2-H+(h+w)*q+g ≤ J)
    (a : H-w*q ≤ f1) (b : H-(w+2/7)*q ≤ f2) :
    min (7/12-f1) (1/2-f2) ≤ J := by
  rcases le_total (7/24 : ℝ) q with q1|q1
  · apply le_trans (min_le_left _ _)
    linarith only [a,hp,hl,mul_le_mul_of_nonneg_left q1 hh]
  · apply le_trans (min_le_right _ _)
    rcases le_total h (2/7) with h1|h1
    · linarith only [b,hp,hl,mul_le_mul_of_nonneg_left q1 (sub_nonneg.mpr h1)]
    · linarith only [b,hp,hg,mul_le_mul_of_nonneg_right h1 hq]

theorem tangentExpense {k x r : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    r-k*r^3 ≤ 2*k*x^3 + max 0 (1-3*k*x^2) := by
  have h : (1-3*k*x^2)*r ≤ max 0 (1-3*k*x^2) := by
    rcases le_total (1-3*k*x^2) 0 with ha|ha
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg ha hr) (le_max_left _ _)
    · exact le_trans (mul_le_of_le_one_right ha hu) (le_max_right _ _)
  linarith only [h,mul_nonneg (mul_nonneg hk (sq_nonneg (r-x)))
    (show 0 ≤ r+2*x by positivity)]

theorem tangentSource {C P r x : ℝ} (hc : 9/10 ≤ C) (hp : 0 ≤ P)
    (hr : r ≤ 1/2) (hx : x ≤ 1/2) :
    C*x^2-x^3/3+P*(1-x)^3+(2*C*x-x^2-3*P*(1-x)^2)*(r-x) ≤
    C*r^2-r^3/3+P*(1-r)^3 := by
  linarith only [mul_nonneg (sq_nonneg (r-x)) (show 0 ≤ 3*C-r-2*x by linarith),
    mul_nonneg (mul_nonneg hp (sq_nonneg (r-x))) (show 0 ≤ 3-r-2*x by linarith)]

theorem highSource {C P r l u : ℝ} (hc : 9/10 ≤ C) (hp : 0 ≤ P)
    (hl : 0 ≤ l) (hr : l ≤ r) (hu : r ≤ u) (hb : u ≤ 1) :
    C*l^2-l^3/3+P*(1-u)^3 ≤ C*r^2-r^3/3+P*(1-r)^3 := by
  have hz : 0 ≤ r := hl.trans hr
  have h₁ : 0 ≤ 3*C*(r+l)-(r^2+r*l+l^2) := by
    nlinarith [mul_nonneg (show 0 ≤ C-9/10 by linarith) (add_nonneg hz hl)]
  have h₂ : 0 ≤ (1-r)^2+(1-r)*(1-u)+(1-u)^2 := by
    have h₃ : 0 ≤ 1-u := by linarith
    have h₄ : 0 ≤ 1-r := by linarith
    positivity
  linarith only [mul_nonneg (sub_nonneg.mpr hr) h₁,
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu)) h₂]

theorem account {n a t D J U G f A B p q W err : ℝ}
    (hh : n ≤ (t-a)*(a^2+D)+f-J-U-G-W+err)
    (hw : A ≤ J+W)
    (hj : 0 ≤ W)
    (hk : f+B+3/10000*p ≤ q + (t-a)^2*(2*a+t)/3+1999/2000*A) :
    n + U + G + J/2000 + 3/10000*p ≤
        (t-a)*D + (t^3-a^3)/3 + q-B+err := by
  linarith

#print axioms row
#print axioms cut
#print axioms gap
#print axioms twoPrices
#print axioms tangentExpense
#print axioms tangentSource
#print axioms highSource
#print axioms account
end Toll

namespace Toll
set_option maxHeartbeats 1800000

theorem slope {x y r s u v : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ y)
    (he : (s-r)*y ≤ y-x)
    (hk : 382/1000 ≤ v) (ha : u-v ≤ 19/100*(s-r)) :
    (u-3/10000)*x^3 ≤ (v-3/10000)*y^3 := by
  have hy : 0 ≤ y := hx.trans hu
  have h₁ : 0 ≤ y^3-x^3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ y^2+x*y+x^2 by positivity)]
  have h₂ : (s-r)*x ≤ y-x := by
    rcases le_total r s with h|h
    · linarith only [he,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]
    · linarith only [hu,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hx]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ x^3 by positivity),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg x),
    mul_le_mul_of_nonneg_right hk h₁, h₁,
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ y^2+x*y by positivity)]

theorem normalized {a t r m s f u : ℝ} (h : t=1-r*u)
    (he : f+3/10000*(a^3+2*r^2*u^2)+s ≤ (r*u)^2-(r*u)^3/3+m*a^3) :
    f+3/10000*(a^3+(1-t)^2+(1-t)^3)+s ≤ (1-t)^2*(2+t)/3+m*a^3 ∨ t<0 := by
  rcases le_or_gt 0 t with hh|hh
  · left
    rw [h] at hh ⊢
    linarith only [he,mul_nonneg hh (sq_nonneg (r*u))]
  exact Or.inr hh

theorem cycle {A B C a b c x y z d e f p r err : ℝ}
    (ha : A+d ≤ (c^3-a^3)/3+z-x)
    (hb : B+e ≤ (a^3-b^3)/3+x-y)
    (hc : C+f ≤ (b^3-c^3)/3+y-z)
    (h : 9*p-5+2*r ≤ A+B+C+err) :
    9*p-5+2*r+d+e+f ≤ err := by linarith

#print axioms slope
#print axioms normalized
#print axioms cycle
end Toll
