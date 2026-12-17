import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Rect
set_option maxHeartbeats 1200000
-- Singleton masses a,b,c; wedge masses i,j,k, missing the corresponding
-- edge.  z denotes triangles. Relabel to make a a largest singleton.
theorem three {a b c i j k z : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hz : 0 ≤ z) (hab : b ≤ a) (hac : c ≤ a) :
    (a+b+c+2*(i+j+k)+3*z)^2 ≤
    5*(a^2+b^2+c^2+2*(a*(j+k)+b*(i+k)+c*(i+j))+2*z*(a+b+c)+(i+j+k+z)^2+z^2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) hj
  have h₂ := mul_nonneg (sub_nonneg.mpr hac) hk
  have h₃ : 0 ≤ (b+c)*(i+j+k+z) := by positivity
  linarith [sq_nonneg (2*a-(b+c)/2-(i+j+k)+z),sq_nonneg (b-c),sq_nonneg (b+c)]

theorem aggregate {g u p m J : ℝ} (hu : 0 ≤ u)
    (h : J ≤ 3*p) (hc : (3*m)^2 ≤ 5*J) :
    3*m^2 ≤ 5*p ∧ u^2*(g-5*u/12) ≤ g^2*u*p+g*u^2*(1-m) := by
  have hm : 3*m^2 ≤ 5*p := by linarith
  constructor
  · exact hm
  · linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ g^2*u by positivity),
              mul_nonneg hu (sq_nonneg (6*g*m-5*u))]

-- Quadratic loss for a split reverse-pair graph with principal clique of mass a.
theorem splitCase {a t D loss : ℝ} (ha : 0 < a) (h : D^2 ≤ 4*a*loss) :
    0 ≤ a*(t-a)^2+(a-t)*D+loss := by
  apply nonneg_of_mul_nonneg_right _ ha
  linarith [sq_nonneg (2*a*(t-a)-D)]

theorem upLarge {z x F : ℝ} (hx : 6/5*F^2 ≤ x) :
    z^3*F ≤ x*z^2+9/40*z^4 := by
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg z),
    mul_nonneg (sq_nonneg z) (sq_nonneg (12*F-5*z)),
    sq_nonneg (z^2)]

theorem upShort {z F : ℝ} (hz : 0 ≤ z) (hf : 0 ≤ F) :
    z^3*F ≤ 10*F^4+9/40*z^4 := by
  have h := mul_nonneg (sq_nonneg (3*z-10*F))
    (show 0 ≤ 9*z^2+20*z*F+100/3*F^2 by positivity)
  linarith [show 0 ≤ F^4 by positivity]

theorem residual {z y : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hy : 0 ≤ y) :
    z^6/40 + 6/7*z*(max (y-7/12*z) 0)^2 ≤ (y-z^2/2)^2+y^3/3 := by
  by_cases h : y ≤ 7/12*z
  · rw [max_eq_right (by linarith : y-7/12*z ≤ 0)]
    have h₀ := mul_nonneg (sq_nonneg (y-2/5*z^2)) (show 0 ≤ y+4/5*z^2 by positivity)
    have h₁ := mul_nonneg (sq_nonneg (y-z^2/2+2/25*z^4)) (show (0:ℝ) ≤ 1 by norm_num)
    have h₂ := mul_nonneg (show 0 ≤ z^6 by positivity) (show 0 ≤ 1-z^2 by nlinarith)
    linarith [show 0 ≤ z^6 by positivity]
  · rw [max_eq_left (by linarith : 0 ≤ y-7/12*z)]
    have h₀ : 0 ≤ y-7/12*z := by linarith
    have h₁ : y-7/12*z ≤ y-z^2/2 := by nlinarith
    have hh := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ (y-z^2/2)+(y-7/12*z) by linarith)
    have h₂ := mul_nonneg h₀ (show 0 ≤ y^2+y*(7/12*z)+(7/12*z)^2 by positivity)
    have h₃ : z^3 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z+z^2 by positivity)]
    linarith [mul_nonneg (show 0 ≤ z^3 by positivity) (sub_nonneg.mpr h₃),
      mul_le_mul_of_nonneg_right hz' (sq_nonneg (y-7/12*z)),
      show 0 ≤ z^3 by positivity, sq_nonneg (y-7/12*z)]

theorem downShort {z y : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hy : y ≤ 21/100*z^2) :
    z^6/40 + z^4/20 + 6/7*z*(max (y-7/12*z) 0)^2 ≤ (y-z^2/2)^2 := by
  rw [max_eq_right (show y-7/12*z ≤ 0 by nlinarith)]
  have h := mul_nonneg (show 0 ≤ z^2/2-y-29/100*z^2 by linarith)
    (show 0 ≤ z^2/2-y+29/100*z^2 by nlinarith)
  linarith [mul_nonneg (show 0 ≤ z^4 by positivity) (show 0 ≤ 1-z^2 by nlinarith),
    show 0 ≤ z^4 by positivity]
#print axioms three
#print axioms aggregate
#print axioms splitCase
#print axioms upLarge
#print axioms upShort
#print axioms residual
#print axioms downShort
end Rect
