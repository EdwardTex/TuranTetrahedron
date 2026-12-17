import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Split
set_option maxHeartbeats 3200000
-- The one descent case: p=1-q, q is the first increase.
noncomputable def one (a u q d : ℝ) :=
  d-(a-u)*(q^2+(1-q)^2)-1/3+(1-q)*q^2+u^2+u^3
noncomputable def two (a u d : ℝ) := d-a-1/3+u+u^2+u^3

lemma cubeTangent {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    3*x^2*u ≤ u^3+2*x^3 ∧ 3*x*u^2 ≤ 2*u^3+x^3 := by
  constructor
  · linarith only [mul_nonneg (sq_nonneg (u-x)) (show 0 ≤ u+2*x by positivity)]
  · linarith only [mul_nonneg (sq_nonneg (u-x)) (show 0 ≤ 2*u+x by positivity)]

lemma hole {a d : ℝ} (ha : 0 ≤ a) (hd : 12*(a+1)*d ≤ a^3*(a+4))
    {c k : ℝ} (_hc : 0 ≤ c) (hk : a ≤ k) (h : k^2*(k+4) ≤ 12*c*(k+1)) :
    d ≤ c*a := by
  have e : a^2*(a+4)*(k+1) ≤ k^2*(k+4)*(a+1) := by
    have hk' : 0 ≤ k := ha.trans hk
    linarith only [mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ a^2*k+a*k^2+a^2+5*a*k+k^2+4*a+4*k by positivity)]
  have l : a^2*(a+4) ≤ 12*c*(a+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < k+1 by linarith)
    linarith only [e,mul_le_mul_of_nonneg_right h (show 0 ≤ a+1 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < a+1 by positivity)
  linarith only [hd,mul_le_mul_of_nonneg_left l ha]

lemma oneSmall {a u q d : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hq' : q ≤ 1) (hd : d ≤ 21*a/100) (hc : 125*u^3 ≤ a+1) :
    one a u q d ≤ -(a+1)/500 := by
  have hl := cubeTangent hu (show (0:ℝ) ≤ 1/5 by norm_num)
  have lu : u ≤ 1/5+a/15 := by linarith only [hl.1,hc]
  have hx : (1-q)*q*(q-2/5) ≤ 7/100 := by
    linarith only [mul_nonneg hq (sq_nonneg (q-3/4)),sq_nonneg (q-3/4-1/16)]
  unfold one
  have hb : q^2+(1-q)^2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right lu (show 0 ≤ q^2+(1-q)^2 by positivity),
    mul_le_mul_of_nonneg_left hb ha,mul_nonneg ha (sq_nonneg (q-1/2)),hl.2,hc,hx,hd,ha]

lemma oneLarge {a u q d : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hh : 12*(a+1)*d ≤ a^3*(a+4)) (hd : d ≤ a/3+32/147)
    (hc : 125*u^3 ≤ a+1) :
    one a u q d ≤ -(a+1)/500 := by
  have hl := cubeTangent hu (show (0:ℝ) ≤ 69/250 by norm_num)
  have hb : 7/10 ≤ a-u := by linarith only [hl.1,hc,ha]
  have hm : (a-u)/2+5/24-1/80 ≤
      (a-u)*(q^2+(1-q)^2)+1/3-(1-q)*q^2 := by
    linarith only [mul_nonneg hq (sq_nonneg (q-1/2)),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (q-1/2)),
      sq_nonneg (q-1/2-5/56)]
  unfold one
  rcases le_total a (8/5) with h|h
  · have h₁ := hole (by linarith : 0 ≤ a) hh (show (0:ℝ) ≤ 46/100 by norm_num) h (by norm_num)
    linarith only [h₁,hm,h,hl.1,hl.2,hc,ha]
  · linarith only [hm,hd,h,hl.1,hl.2,hc]

lemma shortDrop {a t d : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (ht' : 0 < t)
    (h : 12*t*d ≤ a^3*(4*t-3*a)) (hd : 3*d ≤ t*(t-a)^2) :
    d ≤ 3*t^3/64 := by
  rcases le_total a (5*t/8) with h₁|h₁
  · have hi : a^3*(4*t-3*a) ≤ (5*t/8)^3*(4*t-3*(5*t/8)) := by
      let k := 5*t/8
      have hk : 0 ≤ k := by unfold k; positivity
      have hm : 0 ≤ t-k := by unfold k; linarith
      have hb : 0 ≤ k-a := sub_nonneg.mpr h₁
      change a^3*(4*t-3*a) ≤ k^3*(4*t-3*k)
      linarith only [mul_nonneg hb (show 0 ≤ 4*(t-k)*(k^2+k*a+a^2)
          +(k-a)*(k^2+2*k*a+3*a^2) by positivity)]
    apply le_of_mul_le_mul_left _ ht'
    linarith only [h,hi,show 0 ≤ t^4 by positivity]
  · have hs : (t-a)^2 ≤ (3*t/8)^2 := by nlinarith
    linarith only [hd,mul_le_mul_of_nonneg_left hs ht'.le]

lemma twoDrops {a u d : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hc : 125*u^3 ≤ a+1)
    (hl : d ≤ 3*(a+1)^3/64+a^3/3) (hr : d ≤ (a+1)/3) :
    two a u d ≤ -(a+1)/500 := by
  have h := cubeTangent hu (show (0:ℝ) ≤ 1/5 by norm_num)
  unfold two
  rcases le_total a 1 with hh|hh
  · linarith only [ha,h.1,h.2,hc,hl,mul_nonneg ha (sub_nonneg.mpr hh),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hh)]
  · linarith only [hh,h.1,h.2,hc,hr]

lemma wide {a u q : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hh : q ≤ 1)
    (hc : u^3+u^2+u+4+(a+1)/500 ≤ a/2) :
    one a u q 4 ≤ -(a+1)/500 ∧ two a u 8 ≤ -(a+1)/500 := by
  have ha : 8 ≤ a := by linarith only [hc,hu,sq_nonneg u,show 0 ≤ u^3 by positivity]
  have hw : (1-q)*q^2 ≤ 1/4 := by
    linarith only [sq_nonneg (q-1/2),mul_nonneg hq (sq_nonneg (1-q))]
  unfold one two
  constructor
  · linarith only [hc,hw,mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (q-1/2)),
      mul_nonneg (mul_nonneg hu hq) (sub_nonneg.mpr hh)]
  · linarith only [ha,hc]

#print axioms cubeTangent
#print axioms hole
#print axioms oneSmall
#print axioms oneLarge
#print axioms shortDrop
#print axioms twoDrops
#print axioms wide
end Split
