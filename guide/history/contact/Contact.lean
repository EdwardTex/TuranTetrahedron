import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
noncomputable section
namespace Contact
open Finset

-- Split one atom. Only its diagonal can be lost in the reward.
theorem splitGain {a x m : ℝ} (hx : 0 < x) (hm : a < m) :
    0 < 3*x^2*m-3*a*x^2 := by
  linarith only [mul_pos (pow_pos hx 2) (sub_pos.mpr hm)]

-- If xy is missing, H uses at most one of the two indices.
-- Interpolation of the value, including the diagonal and both orders of xy.
def merged (base a z x y u v l k : ℝ) :=
  base+x*u+y*v+3*a*(z+(x+y)^2+2*(x*l+y*k))
theorem merge (b a z x y u v l k : ℝ) :
    (x+y)*merged b a z x y u v l k =
      x*merged b a z (x+y) 0 u v l k + y*merged b a z 0 (x+y) u v l k := by
  unfold merged
  ring

def excess (a x : ℝ) := x*max (x-a/4) 0

theorem inc {a x y : ℝ} (h : 0 ≤ x) (e : x ≤ y) :
    excess a x ≤ excess a y := by
  exact mul_le_mul e (max_le_max (by linarith) le_rfl)
    (le_max_right _ _) (h.trans e)

theorem top {a x : ℝ} (n : 0 ≤ a) (h : a/2 ≤ x) (g : x ≤ 3*a/4) :
    7*((a-x)*(a-x-a/4)) + 2*(3*a/4)*(x-(a-x)) ≤ 7/8*a^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 23*a-28*x by linarith)]

theorem high {a x : ℝ} (hi : a ≤ 1/10) (h : 3*a/4 ≤ x) (g : x ≤ a) :
    a-x+2*x*(x-(a-x)) ≤ a/4+37/24*a^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 1-4*x-a by linarith),sq_nonneg a]

theorem headIncrement {a x y : ℝ} (g : x ≤ 3*a/4)
    (u : a-x ≤ y) (v : y ≤ x) :
    excess a y-excess a (a-x) ≤ 3*a/4*(y-(a-x)) := by
  unfold excess
  rw [max_eq_left (show 0 ≤ y-a/4 by linarith),max_eq_left (show 0 ≤ a-x-a/4 by linarith)]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

def obstacle (a : ℝ) := 324/25*a^3
theorem singleton {a x : ℝ} (na : 0 ≤ a) (nx : 0 ≤ x) :
    3*a*x^2-5/9*x^3 ≤ obstacle a := by
  unfold obstacle
  linarith only [mul_nonneg (sq_nonneg (x-18/5*a)) (show 0 ≤ x+9/5*a by linarith)]

theorem ranks {x y a z : ℝ} (head : x ≤ 7/8*a^2)
    (middle : y ≤ 24*(a/3*(a/3-a/4))) (tail : z ≤ a/4+x+y) :
    z ≤ a/4+37/24*a^2 := by linarith only [head,middle,tail]

def envelope (a : ℝ) := 3*a^2/8+37*a^3/24
theorem step {a b f g z : ℝ} (ab : a ≤ b) (hi : b ≤ 1/10)
    (sl : z ≤ b/4+37/24*b^2) (dual : g-f ≤ 3*(b-a)*z) :
    g-f ≤ envelope b-envelope a+(b-a)^2 := by
  unfold envelope
  linarith only [dual,mul_le_mul_of_nonneg_left sl (sub_nonneg.mpr ab),
    mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ 15-37*(2*b+a) by linarith)]

theorem endpoints {a b : ℝ} (n : 0 ≤ a) (ab : a ≤ b) :
    obstacle a-envelope a ≤ max 0 (obstacle b-envelope b) := by
  unfold obstacle envelope
  rcases le_total ((324/25-37/24)*a) (3/8) with e|e
  · apply le_trans _ (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg a)]
  apply le_trans _ (le_max_right _ _)
  have t : a^2 ≤ b^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left (sub_nonneg.mpr e) (sub_nonneg.mpr t),
    mul_le_mul_of_nonneg_left ab (sq_nonneg b)]

theorem threshold {rho pi z : ℝ} (hi : pi ≤ 557459921942/1000000000000)
    (price : rho+3*(21/500)*z ≤ pi+max (envelope (21/500)) (obstacle (21/500)))
    (d : 5/9 ≤ rho) : z < 22735/1000000 := by
  unfold envelope obstacle at price
  norm_num at price
  linarith only [hi,price,d]

theorem localPrice {s a z r t f g p : ℝ} (na : 0 ≤ a)
    (rank : z ≤ a*s*r+t*a^2) (g0 : g ≤ p)
    (diff : f ≤ g+3*a*z) : f ≤ p+3*a^2*s*r+3*t*a^3 := by
  linarith only [g0,diff,mul_le_mul_of_nonneg_left rank na]

theorem tail {a q e s b : ℝ} (lp : 3*(2*a)*q-3*a*q ≤ e+12*a^2*s*b)
    (ha : 0 < a) : q ≤ e/(3*a)+4*a*s*b := by
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith)]
  linarith only [lp]

#print axioms splitGain
#print axioms merge
#print axioms singleton
#print axioms inc
#print axioms top
#print axioms headIncrement
#print axioms high
#print axioms ranks
#print axioms step
#print axioms endpoints
#print axioms threshold
#print axioms localPrice
#print axioms tail
end Contact
