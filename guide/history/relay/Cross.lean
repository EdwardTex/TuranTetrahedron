import Relay
namespace Relay
set_option maxHeartbeats 1600000

lemma cutoff {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    let r := max (3/25) (21/100*z^2)
    r + 2*r^3 ≤ gap z := by
  dsimp
  rcases le_total (21/100*z^2) (3/25) with h|h
  · rw [max_eq_left h]
    linarith only [(profile hz hu).2.1]
  rw [max_eq_right h]
  have h2 : z^2 ≤ z := by nlinarith
  have h6 : z^6 ≤ z := by
    have t : z^3 ≤ z := by nlinarith [mul_le_mul_of_nonneg_right h2 hz]
    have p : (z^3)^2 ≤ z^2 := pow_le_pow_left₀ (by positivity) t 2
    linarith
  unfold gap L
  linarith only [h2,h6,hu,min_le_right (1/3+39/100*z) (101/200-59/400*z)]

lemma interpolate {z r y u F P : ℝ} (hz : 0 < z) (hy : 0 ≤ y) (hr : 3/25 ≤ r)
    (hr' : 21/100*z^2 ≤ r) (hP : u^3/3+y*u^2 ≤ P)
    (h0 : (1+z^3)*F ≤ u^3/3+z^3/10)
    (ha : F ≤ u^3/3) (hb : F ≤ 21/100*u^2) :
    (1+z^3)*F ≤ P+5/6*max (r*z-y) 0*z^2 := by
  have h1 := descendEnd hz.le hr' ha hb
  rcases le_total (r*z) y with h|h
  · rw [max_eq_right (by linarith : r*z-y ≤ 0)]
    linarith only [h1,hP,mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  rw [max_eq_left (by linarith : 0 ≤ r*z-y)]
  have hp : 0 < r*z := mul_pos (by linarith) hz
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hP hp.le,
    mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right h1 hy,
    mul_le_mul_of_nonneg_right hr (mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z^3 by positivity))]

lemma crossCost {z r y g : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hs : y ≤ r*z) (hg : r+2*r^3 ≤ g) :
    5/6*(r*z-y)*z^2+y*z^2+2*y^3+(r*z-y)*z^2/6 ≤ g*z^3 := by
  have h := pow_le_pow_left₀ hy hs 3
  linarith only [h,mul_le_mul_of_nonneg_right hg (show 0 ≤ z^3 by positivity)]
lemma rawCost {f d t : ℝ} (hf : 0 ≤ f) (hd : 2*d ≤ f+t) :
    2*d*f ≤ f^2+f*t := by linarith only [mul_le_mul_of_nonneg_left hd hf]
lemma growth {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    u^3/3+y*u^2 ≤ (u+y)^3/3 := by
  linarith only [show 0 ≤ u*y^2 by positivity,show 0 ≤ y^3 by positivity]
#print axioms cutoff
#print axioms interpolate
#print axioms crossCost
#print axioms rawCost
#print axioms growth
end Relay
