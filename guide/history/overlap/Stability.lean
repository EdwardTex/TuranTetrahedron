import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Stability
set_option maxHeartbeats 1800000
lemma root {x y : ℝ} (hy : 0 ≤ y) (hh : x^3 ≤ y^3) : x ≤ y := by
  by_contra! h
  have h₁ : 0 < x-y := sub_pos.mpr h
  have hx := lt_of_le_of_lt hy h
  linarith only [hh,mul_pos h₁ (show 0 < x^2+x*y+y^2 by positivity)]

lemma anchor {a w r e : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hd : a-w ≤ 8*e) (h : 2*r^3/3 ≤ e^3+(a-w)*r^2) :
    r^2 ≤ 162*e^2 := by
  have hu : r^3 ≤ 2051*e^3 := by
    linarith only [h,mul_le_mul_of_nonneg_right hd (sq_nonneg r),
      mul_nonneg (sq_nonneg (r-16*e)) (show 0 ≤ 2*r+16*e by positivity)]
  apply root (show 0 ≤ 162*e^2 by positivity)
  linarith only [mul_self_le_mul_self (show 0 ≤ r^3 by positivity) hu,show 0 ≤ e^6 by positivity]

lemma leakage {t v l k f J : ℝ} (ht : 4*v ≤ t) (hl : l ≤ v)
    (hs : l+k+f = t) (h : k*l^2 ≤ J) :
    l ≤ f ∨ t*l^2 ≤ 2*J := by
  by_cases h₁ : l ≤ f
  · exact Or.inl h₁
  right
  linarith only [h,mul_le_mul_of_nonneg_right (show t ≤ 2*k by linarith) (sq_nonneg l)]

lemma small {A e s : ℝ} (ha : 0 ≤ A) (ht : A ≤ 26*e) (he : 0 ≤ e)
    (hu : A ≤ 1) (hs : 0 ≤ s) (hh : e^3=s^2) : A^3 ≤ 133*s := by
  have h₁ : A^3 ≤ (26*e)^3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ A^2+A*(26*e)+(26*e)^2 by positivity)]
  have h₂ : A^3 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg A)]
  have h₃ : (A^3)^2 ≤ 17576*s^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ A^3 by positivity),hh]
  nlinarith

lemma move {A w s : ℝ} (ha : 0 ≤ A) (hu : A ≤ 1) (hs : 0 ≤ s)
    (hb : A*w^2 ≤ 875*s^2) : A*w ≤ 30*s := by
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ A*w^2 by positivity)]

lemma rate {t u : ℝ} : (1/2+t)^2-u^2+(u^2-(1/2)^2)=t+t^2 ∧
    t*((1/2+t)^2-(1/2)^2)=t^2*(1+t) := by constructor <;> ring
#print axioms root
#print axioms anchor
#print axioms leakage
#print axioms small
#print axioms move
#print axioms rate
end Stability
