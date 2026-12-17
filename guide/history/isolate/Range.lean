import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Bands
set_option maxHeartbeats 1600000

lemma tiny {A : ℝ} (ha : 1 ≤ A) (hb : A ≤ 5) :
    125*(A/15)^3 ≤ A := by
  linarith only [mul_nonneg (show 0 ≤ A by linarith)
    (show 0 ≤ 25-A^2 by nlinarith),ha]

lemma chord {A s t : ℝ} (hs : 0 ≤ s) (lo : s ≤ A) (hi : A ≤ t) :
    A^2 ≤ (t+s)*A-t*s ∧ A^3 ≤ (t^2+t*s+s^2)*A-s*t*(s+t) := by
  have m := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  constructor
  · linarith only [m]
  · linarith only [mul_nonneg m (show 0 ≤ A+s+t by linarith)]

lemma smallOne {A : ℝ} (ha : 5 ≤ A) (hb : A ≤ 8) :
    (A-1)/3+32/147-(A-1-A/15)/2-1/6+(A/15)^2+(A/15)^3 ≤ -A/500 := by
  have h := chord (by norm_num) ha hb
  linarith only [ha,hb,h.1,h.2]
lemma smallTwo {A : ℝ} (ha : 5 ≤ A) (hb : A ≤ 12) :
    A/3-(A-1)-1/3+A/15+(A/15)^2+(A/15)^3 ≤ -A/500 := by
  have h := chord (by norm_num) ha hb
  linarith only [ha,hb,h.1,h.2]

lemma path {A q : ℝ} (ha : 5 ≤ A) (hq : 0 ≤ q) (_hq' : q ≤ 1) :
    (A-1-19/4*(A/15))/2+1/6 ≤
      (A-1-19/4*(A/15))*(q^2+(1-q)^2)+1/3-(1-q)*q^2 := by
  have hx : (1-q)*q^2 ≤ 1/6 := by
    linarith only [mul_nonneg (show 0 ≤ q+1/3 by linarith) (sq_nonneg (q-2/3))]
  linarith only [hx,mul_nonneg (show 0 ≤ A-1-19/4*(A/15) by linarith)
    (sq_nonneg (q-1/2))]

lemma midOne {A : ℝ} (ha : 8 ≤ A) (hb : A ≤ 42) :
    2+2*(A/15)^3/5-(A-1-19/4*(A/15))/2-1/6 ≤ -A/500 := by
  have h := chord (by norm_num) ha hb
  linarith only [ha,hb,h.2]

lemma largeOne {A : ℝ} (ha : 42 ≤ A) :
    2+17/4*(A/15)-(A-1-19/4*(A/15))/2-1/6 ≤ -A/500 := by linarith
lemma largeTwo {A : ℝ} (ha : 12 ≤ A) :
    2+17/4*(A/15)-(A-1-19/4*(A/15))-1/3 ≤ -A/500 := by linarith

#print axioms tiny
#print axioms chord
#print axioms smallOne
#print axioms smallTwo
#print axioms path
#print axioms midOne
#print axioms largeOne
#print axioms largeTwo
end Bands
