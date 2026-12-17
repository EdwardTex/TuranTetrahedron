import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Relay
set_option maxHeartbeats 2400000
noncomputable def L (z : ℝ) := min (1/3+39/100*z) (101/200-59/400*z)
noncomputable def gap (z : ℝ) := 1173/2000-L z
lemma profile {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    1/3 ≤ L z ∧ 1/8 ≤ gap z ∧ 21/100*z^2 ≤ gap z := by
  have h0 := min_le_left (1/3+39/100*z) (101/200-59/400*z)
  have h1 := min_le_right (1/3+39/100*z) (101/200-59/400*z)
  unfold gap L
  refine ⟨le_min (by linarith) (by linarith),?_,?_⟩
  · linarith
  · linarith [mul_nonneg hz (show 0 ≤ 1-z by linarith)]
lemma improves {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    1/270+z/4-z^3/40+1/4000 ≤ gap z := by
  unfold gap L
  have h1 := min_le_right (1/3+39/100*z) (101/200-59/400*z)
  linarith only [h1,hu,mul_nonneg (sq_nonneg (z-1)) (show 0 ≤ z+2 by positivity)]
lemma accounting : (1173:ℝ)/2000+1/3000 ≤ 7/12+1/270 := by norm_num
lemma firstLine {t v x : ℝ} (ht : 0 ≤ t) (_hv : 0 ≤ v) (hx : 0 ≤ x)
    (hs : 3*v ≤ t) :
    t*((x+v)^3/3-99/100*(t+x)*x^2+x^3/3-v^3/3) ≤ 39/100*v^4 := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ t*x^2 by positivity)
  linarith only [h,sq_nonneg (10*v^2-13*t*x),show 0 ≤ t*x^3 by positivity,
    show 0 ≤ t^2*x^2 by positivity,show 0 ≤ v^4 by positivity]
lemma secondSmaller {s : ℝ} (hs : 1/3 ≤ s) :
    L s = 101/200-59/400*s := by
  unfold L
  rw [min_eq_right (by linarith : (101:ℝ)/200-59/400*s ≤ 1/3+39/100*s)]

lemma endCost {u F : ℝ} (hu : 0 ≤ u) (hf : F ≤ 21/100*u^2) :
    2*F ≤ u^3/3+1/10 := by
  linarith only [hf,mul_nonneg (sq_nonneg (u-21/25)) (show 0 ≤ u+21/50 by positivity)]

lemma riseOne {u x F P : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hu : u ≤ 1)
    (hf : 2*F ≤ u^3/3+1/10) (hp : (u-x)^3/3 ≤ P) :
    2*F ≤ P+x+1/10 := by
  linarith only [hf,hp,mul_nonneg hx (show 0 ≤ 1-u^2 by nlinarith),
    mul_nonneg (sq_nonneg x) (show 0 ≤ 3*u-x by linarith)]

lemma rise {z x F P C g : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (hx : 0 ≤ x) (hc : 0 ≤ C)
    (hg : 1/8 ≤ g) (h0 : F ≤ P+C) (h1 : 2*F ≤ P+x+1/10) :
    (1+z^3)*F ≤ P+C+x*z^2+(g-1/40)*z^3 := by
  have h : z^3 ≤ z^2 := by linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg z)]
  have h' : 0 ≤ 1-z^3 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h0 h',mul_le_mul_of_nonneg_right h1
    (show 0 ≤ z^3 by positivity),mul_le_mul_of_nonneg_left h hx,
    mul_nonneg hc (show 0 ≤ z^3 by positivity),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ z^3 by positivity)]

lemma descendStart {z u F : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1)
    (h0 : F ≤ u^3/3) (h1 : 2*F ≤ u^3/3+1/10) :
    (1+z^3)*F ≤ u^3/3+z^3/10 := by
  have h' : 0 ≤ 1-z^3 := by
    linarith only [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z+z^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h0 h',
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ z^3 by positivity)]
lemma descendEnd {z u F g : ℝ} (hz : 0 ≤ z) (hg : 21/100*z^2 ≤ g)
    (h0 : F ≤ u^3/3) (h1 : F ≤ 21/100*u^2) :
    (1+z^3)*F ≤ u^3/3+g*z*u^2 := by
  linarith only [h0,mul_le_mul_of_nonneg_right h1 (show 0 ≤ z^3 by positivity),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ z*u^2 by positivity)]

lemma descend {z u F g y P : ℝ} (hz : 0 < z) (hy : 0 ≤ y) (hg : 1/8 ≤ g)
    (hP : u^3/3+y*u^2 ≤ P)
    (h0 : (1+z^3)*F ≤ u^3/3+z^3/10)
    (h1 : (1+z^3)*F ≤ u^3/3+g*z*u^2) :
    (1+z^3)*F ≤ P+4/5*max (g*z-y) 0*z^2 := by
  rcases le_total (g*z) y with h|h
  · rw [max_eq_right (by linarith : g*z-y ≤ 0)]
    linarith only [h1,hP,mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  rw [max_eq_left (by linarith : 0 ≤ g*z-y)]
  have hp : 0 < g*z := mul_pos (by linarith) hz
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hP hp.le,
    mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right h1 hy,
    mul_le_mul_of_nonneg_right hg (mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z^3 by positivity))]
#print axioms profile
#print axioms improves
#print axioms accounting
#print axioms firstLine
#print axioms secondSmaller
#print axioms endCost
#print axioms riseOne
#print axioms rise
#print axioms descendStart
#print axioms descendEnd
#print axioms descend
end Relay
