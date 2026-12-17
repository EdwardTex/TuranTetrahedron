import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Mixed
set_option maxHeartbeats 800000
/-- With the drop in the main class mass scaled to one, choose the slope
of a linear lower bound for the saving on cross pairs. -/
noncomputable def tau (b : ℝ) := min b 2 / 2 - (min b 2)^2/16

theorem cross {b f g h l : ℝ} (_hb : 0 ≤ b) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hh : g ≤ h) (hl : 0 ≤ l) (hu : l ≤ 3/4) (hc : l*h ≤ tau b) :
    2*f - f^2 - f*min (b/2) g ≤ 1-l*g := by
  have t₁ := min_le_left b (2:ℝ)
  have t₂ := min_le_right b (2:ℝ)
  rcases le_total g (min b 2/2) with t|t
  · rw [min_eq_right (by linarith : g ≤ b/2)]
    nlinarith [sq_nonneg (f-1+g/2)]
  · have k : min b 2/2 ≤ min (b/2) g := le_min (by linarith) t
    unfold tau at hc
    nlinarith [sq_nonneg (f-1+min b 2/4), mul_le_mul_of_nonneg_left k hf]

/-- The extra cost available on a marked external pair. -/
theorem clip {s m a l : ℝ} (hs : a ≤ s) (hm : m ≤ a) :
    (s-a)^2 + l*a ≤ (s-m)^2 + l*m + l^2/4 := by
  nlinarith [sq_nonneg (a-m-l/2), mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm)]

theorem clipLow (s m l : ℝ) : l*s ≤ (s-m)^2 + l*m + l^2/4 := by
  nlinarith [sq_nonneg (s-m-l/2)]

theorem onTail (w : ℝ) :
    2*w-w^2-3/4*w ≤ 1-39/64 := by nlinarith [sq_nonneg (w-5/8)]

theorem saving {a b : ℝ} (ha : 13/10 ≤ a) (_hb : 0 ≤ b) :
    a/2 - 14/100 ≤ 39/64*(a-b) + (b-3/16)*tau b := by
  unfold tau
  rcases le_total b 2 with t | t
  · rw [min_eq_left t]
    linarith [mul_nonneg (sub_nonneg.mpr t) (sq_nonneg (b-4/5)),
      sq_nonneg (b-4/5), sq_nonneg (b-4/5-1/100)]
  · rw [min_eq_right t]
    linarith

theorem aggregate {a b h l : ℝ} (ha : 13/10 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hu : l ≤ 3/4) (hc : l*h = tau b) (hh : 0 ≤ h)
    (he : l=3/4 ∨ b=a) :
    a/2 - 14/100 ≤ (a-b)*(l-l^2/4) + l*b*h - l^2*h/4 := by
  have tax : l^2*h ≤ 3/4*tau b := by
    rw [← hc]
    nlinarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hl hh)]
  have z := saving ha hb
  rw [← hc] at z
  rcases he with e|e
  · subst l; linarith
  · subst b; linarith

theorem small {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 13/10) :
    a^3/3 + 1/1000 ≤ a/2+1/12 := by
  nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ (13/10)^2 by nlinarith) ha]

theorem risesBasic {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : p+q=1) :
    a/2+1/12 ≤ a*q^2+q^3/3+(a+q)*p^2+p^3/3 := by
  have t : (p+q)^3=1 := by rw [e]; norm_num
  have j : a*(p+q)^2=a := by rw [e]; ring
  nlinarith [mul_nonneg ha (sq_nonneg (p-q)),mul_nonneg hq (sq_nonneg p),
    mul_nonneg (add_nonneg hp hq) (sq_nonneg (p-q))]

theorem rises {a p q : ℝ} (ha : 13/10 ≤ a) (_hp : 0 ≤ p)
    (hq : 0 ≤ q) (e : p+q=1) :
    a/2+14/100+1/1000 ≤ a*q^2+q^3/3+(a+q)*p^2+p^3/3 := by
  have eq : q = 1-p := by linarith
  subst q
  linarith [mul_nonneg (show 0 ≤ a-13/10 by linarith) (sq_nonneg (p-1/2)),
    mul_nonneg hq (sq_nonneg (p-1/2)),sq_nonneg (p-1/2+1/20),sq_nonneg (p-1/2)]

#print axioms cross
#print axioms clip
#print axioms aggregate
#print axioms rises
#print axioms small
end Mixed

namespace Mixed
/-- z is the square root of the unmarked missing pair mass. -/
theorem anchor {z l : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ l) :
    l*z^2 - l^3/3 ≤ 2/3*z^3 := by
  linarith [mul_nonneg (sq_nonneg (z-l)) (show 0 ≤ 2*z+l by linarith)]

theorem selectCost (f m inside discount : ℝ) :
    min (f+m-inside) (m-discount) =
      m-inside+min f (inside-discount) := by
  rcases le_total f (inside-discount) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : f+m-inside ≤ m-discount)]
    ring
  · rw [min_eq_right h,min_eq_right (by linarith : m-discount ≤ f+m-inside)]
    ring
#print axioms anchor
#print axioms selectCost
end Mixed
