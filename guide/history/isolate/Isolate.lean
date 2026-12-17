import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Isolate
set_option maxHeartbeats 1600000
noncomputable def payout (u z : ℝ) :=
  (4/5)*z^2+(6/5)*u*(1-z)+(1-u)^3/2
noncomputable def exposure (u z : ℝ) := (1-u)^2+2*z

lemma discriminant {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (z : ℝ) :
    (exposure u z)^2 ≤ 17*(payout u z-2/5) := by
  have sq : u^2 ≤ 1 := by nlinarith
  have H : 0 ≤ -272*u^2/5-10064*u/35+590444/1225 := by linarith
  unfold payout exposure
  linarith only [mul_nonneg H (sq_nonneg (u-1/7)),
    sq_nonneg (96*z/5-(4*u^2+62*u/5+4)),hu]

lemma reserve {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (z r : ℝ) :
    2/5+r*exposure u z ≤ payout u z+17*r^2/4 := by
  linarith only [discriminant hu hu' z,sq_nonneg (17*r/2-exposure u z)]

lemma blend (s L L₀ T : ℝ) (h : T ≤ L₀) (h' : 2*T ≤ s+L₀) (hL : L₀ ≤ L) :
    4*s/5+6*T/5 ≤ s+L := by linarith

lemma rise {x v V t b w : ℝ} (hx : 0 ≤ x) (_hV : 0 ≤ V)
    (_hv : 0 ≤ v) (hb : 0 ≤ b) (hw : 0 ≤ w) (ht : t = w + V)
    (h : v + V ≤ t+x) (h' : b ≤ v) :
    max (b-w) 0 ^ 3 / 3 ≤ x*b^2 := by
  rcases le_total b w with hh|hh
  · rw [max_eq_right (by linarith : b-w ≤ 0)]
    simpa using (show 0 ≤ x*b^2 by positivity)
  · rw [max_eq_left (by linarith : 0 ≤ b-w)]
    have h1 : (b-w)^2 ≤ b^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_right (show b-w ≤ x by linarith) (sq_nonneg b),
      show 0 ≤ x*b^2 by positivity]

lemma next {V : ℝ} (h : 0 ≤ V) (x : ℝ) :
    (x+V)^3/3 ≤ x^3/3+2*V^3/5+(19/4)*V*x^2 := by
  linarith only [mul_nonneg h (sq_nonneg (2*V-15*x))]

lemma sharperRow {s : ℝ} : 8*(s-2) ≤ s^2 := by nlinarith [sq_nonneg (s-4)]

lemma high {t f g beta : ℝ} (ht : 2 ≤ t) (hf : 0 ≤ f) (hf' : f ≤ 2)
    (hg : g ≤ 1) (hb : 8*beta ≤ t) :
    2*g+max (2*beta-1) 0*f ≤ t := by
  have h1 : max (2*beta-1) 0 ≤ (t-2)/2 := by
    exact max_le (by linarith) (by linarith)
  linarith only [mul_le_mul_of_nonneg_right h1 hf,
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hf'),hg]
lemma tail (h : ℝ) :
    1/3-(1-h)^3/3+4*h-2*h^2+2*(1-h)^2=2+1/3-(1-h)^3/3 := by ring

#print axioms discriminant
#print axioms reserve
#print axioms blend
#print axioms rise
#print axioms next
#print axioms sharperRow
#print axioms high
#print axioms tail
end Isolate
