import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Current
open Finset
set_option maxHeartbeats 1500000

-- Cyclic rule on three independent bits.
def cycle (a b c : ℝ) := a*(1-b)*c+(1-a)*b*(1-c)
theorem cyclicExpansion (p x y z : ℝ) :
    cycle (p+x) (p+y) (p+z) - cycle p p p =
    (1-2*p)*y - x*y + x*z - y*z := by unfold cycle; ring

-- For one point in each of three equal intervals the quadratic coefficient
-- cancels the six words with a repeated interval, each of half the volume.
def quad (x y z : ℝ) := -x*y + x*z - y*z
theorem cancellation (d : ℝ) :
    2*quad d (-d) d + (quad 0 d d + quad d d 0) +
    (quad 0 (-d) (-d) + quad (-d) (-d) 0) +
    (quad 0 d d + quad d d 0) = 0 := by unfold quad; ring

theorem external (k t u : ℝ) (hk : 0 < k) (ht : 0 < t)
    (h : k*(t*u+t*u-t*u) = 0) : u = 0 := by
  have he : k*t*u = 0 := by linarith
  exact (mul_eq_zero.mp he).resolve_left (mul_pos hk ht).ne'

-- Conflict of two arcs and disjointness of the repeated-letter loss.
def occupied (xy yx xz zx yz zy : Bool) : Bool :=
  (!(xy && yx) && !(xz && zx) && !(yz && zy))

theorem arc : ∀ xy yx xz zx yz zy : Bool,
    occupied xy yx xz zx yz zy = true →
      ((xy && xz) = true → (yx && yz) = false ∧ (zx && zy) = false) ∧
      (xy = false → yx = false → (xz || yz) = true →
        (xy && xz) = false ∧ (yx && yz) = false ∧ (zx && zy) = false) := by
  decide +kernel

-- X,Y read r, Z reads the opposite bit. Use T_r >= w p_r.
theorem repeated (p w s t : ℝ)
    (hp : 0 ≤ p) (hq : p ≤ 1) (hs : w*p ≤ s) (ht : w*(1-p) ≤ t) :
    w*(1+2*p*(1-p)) ≤ (2-p)*s + (2-(1-p))*t := by
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2-p by linarith),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ 2-(1-p) by linarith)]

theorem signCost (a b w : ℝ) (hw : 0 ≤ w) (h : w ≤ a+b) :
    w^2/2 ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem totalCost (w p : ℝ) :
    w^3*(1-2*p*(1-p))+w^3*(1+2*p*(1-p))+3*w^3/2=7*w^3/2 := by ring

theorem rootCost (p w : ℝ) :
    2*w^2 ≤ w^2*(1-2*p*(1-p))+2/3*w^2*(1+2*p*(1-p))+w^2/2 := by
  linarith [sq_nonneg (w*(2*p-1))]

-- Also valid for unequal alphabet sizes along a convergent subsequence.
theorem halfBound (p w : ℝ) (lower : (5:ℝ)/9 ≤ p) (upper : 2*w^2 ≤ 1-p) :
    w < 1/2 := by nlinarith

theorem smaller (x y u v : ℝ) (h : y < x)
    (hu : u = 0 ∨ u = 1) (full : u+v=1) (budget : x*v ≤ y) :
    u = 1 := by
  rcases hu with h0|h1
  · have hv : v = 1 := by linarith
    rw [hv] at budget
    linarith
  · exact h1

theorem equalArc (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (a : x+y ≤ 1) (b : z+t ≤ 1)
    (e : x+y+z+t = 2*(x*t+y*z)) :
    (x=1 ∧ t=1) ∨ (y=1 ∧ z=1) ∨ (x+y+z+t=0) := by
  have eq : x*(1-t)+y*(1-z)+z*(1-y)+t*(1-x)=0 := by linarith
  have h1 := mul_nonneg hx (show 0 ≤ 1-t by linarith)
  have h2 := mul_nonneg hy (show 0 ≤ 1-z by linarith)
  have h3 := mul_nonneg hz (show 0 ≤ 1-y by linarith)
  have h4 := mul_nonneg ht (show 0 ≤ 1-x by linarith)
  by_cases X : x = 0
  · by_cases Y : y = 0
    · right; right; rw [X,Y] at e; linarith
    · have Z : z = 1 := by
        have m : y*(1-z)=0 := by linarith
        linarith [(mul_eq_zero.mp m).resolve_left Y]
      right; left; rw [Z] at eq; constructor
      · rw [Z] at h2 h3; linarith
      · exact Z
  · have T : t = 1 := by
      have m : x*(1-t)=0 := by linarith
      linarith [(mul_eq_zero.mp m).resolve_left X]
    left; rw [T] at eq h1 h4; constructor
    · linarith
    · exact T

theorem smallCost (v : ℝ) (hv : 0 ≤ v) (h : v ≤ 1/6) :
    7*v/72 ≤ 4*v*(v-1/3)^2 - v^3/2 := by
  have h1 : 1/36 ≤ (v-1/3)^2 := by nlinarith
  have h2 : v^2 ≤ 1/36 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h1 hv,mul_le_mul_of_nonneg_left h2 hv]

theorem exclude (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/3)
    (loss : 7*x/72 ≤ x^3/2) : False := by
  have b : x^2 ≤ 1/9 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left b hx.le]

theorem variance {ι : Type} [Fintype ι] (w : ι → ℝ)
    (h : ∑ i, w i = 1) :
    (∑ i, w i*(w i-1/3)^2) =
    (∑ i, w i^3) - 2/3*(∑ i, w i^2) + 1/9 := by
  calc
    _ = ∑ i, (w i^3-2/3*w i^2+1/9*w i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h, mul_one]

-- Pair mass inside any tail is paid by the tail's out-arcs and global slack.
theorem tailCost (mass sq arcs slack rest : ℝ)
    (inside : mass^2 - sq ≤ arcs + slack)
    (outside : arcs ≤ 2*sq + rest) :
    mass^2 ≤ 3*sq + (rest + slack) := by linarith

-- If every smaller letter is a receiver and no others are,
-- the remaining mass must contain a letter no smaller than x.
theorem third (x rem : ℝ) (tiny : x < 1/2)
    (eq : 2*x+rem = 1) (h : rem = 0 ∨ x ≤ rem) : x ≤ 1/3 := by
  rcases h with h|h <;> linarith

end Current
#print axioms Current.tailCost
#print axioms Current.third
#print axioms Current.cyclicExpansion
#print axioms Current.cancellation
#print axioms Current.external
#print axioms Current.arc
#print axioms Current.repeated
#print axioms Current.signCost
#print axioms Current.totalCost
#print axioms Current.rootCost
#print axioms Current.halfBound
#print axioms Current.smaller
#print axioms Current.equalArc
#print axioms Current.smallCost
#print axioms Current.exclude
#print axioms Current.variance
