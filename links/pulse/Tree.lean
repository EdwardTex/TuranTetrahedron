import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Pulse
set_option maxHeartbeats 1200000

-- f is bounded by 2/d, has mean zero on a single label, and carries at
-- least 1/5 of its total energy there. p is its positive first moment.
theorem split (d p q a b : ℝ) (hd : 0 < d)
    (zero : p=q) (energy : d/5 ≤ 2*(p+q))
    (left : d*p ≤ 2*a) (right : d*q ≤ 2*b) :
    d/20 ≤ p ∧ d^2/40 ≤ a ∧ d^2/40 ≤ b := by
  have h : d/20 ≤ p := by linarith
  have h' := mul_le_mul_of_nonneg_left h hd.le
  rw [← zero] at right
  exact ⟨h, by linarith, by linarith⟩

-- A unit test with overlap p with the high subspace has this much
-- quadratic energy, up to an error outside that subspace.
theorem project (d p w r : ℝ) (hd : 0 < d) (hp : d/20 ≤ p)
    (hw : d*p^2 - r ≤ w) : d^3/400 - r ≤ w := by
  have h : (d/20)^2 ≤ p^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h hd.le]

-- The row estimate for an individual positive semidefinite form.
theorem row {J : Type} [Fintype J] (a b : J → ℝ) (c : J → J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ j k, c j k ≤ a j * a k) :
    Real.sqrt (∑ j, ∑ k, b j * b k * c j k) ≤ ∑ j, a j*b j := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sum_nonneg fun i _ => mul_nonneg (ha i) (hb i), ?_⟩
  rw [sq, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_left (h j k) (mul_nonneg (hb j) (hb k))).trans_eq (by ring)

-- The sum of all node lower bounds is controlled by the spectral sum
-- of the compression to the span of the orthogonal tests.
theorem tree {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (a b : I → J → ℝ) (ev : J → ℝ) (L c : ℝ)
    (hl : 0 < L) (mass : ∑ i, p i = L)
    (gain : ∀ i, p i * c ≤ ∑ j, a i j*b i j)
    (col : ∀ j, ∑ i, (a i j)^2 = L*ev j)
    (ortho : ∀ j, ∑ i, (b i j)^2 = 1) :
    Real.sqrt L * c ≤ ∑ j, Real.sqrt (ev j) := by
  have upper : L*c ≤ Real.sqrt L * ∑ j, Real.sqrt (ev j) := by
    calc
      L*c = ∑ i, p i*c := by rw [← sum_mul, mass]
      _ ≤ ∑ i, ∑ j, a i j*b i j := sum_le_sum fun i _ => gain i
      _ = ∑ j, ∑ i, a i j*b i j := sum_comm
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => a i j) (fun i => b i j)).trans
        rw [col, ortho, Real.sqrt_one, mul_one, Real.sqrt_mul hl.le]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hl)
  rw [← mul_assoc, Real.mul_self_sqrt hl.le]
  exact upper

end Pulse
#print axioms Pulse.split
#print axioms Pulse.project
#print axioms Pulse.row
#print axioms Pulse.tree

namespace Pulse
set_option maxHeartbeats 1200000
-- g(t)=q-H((mu+t(y-mu))^3); one negative test controls g(1).
theorem backward (D e a b c : ℝ)
    (ht : -D^3*e ≤ -D^2*a+D*b-c) :
    e+a+b+c ≤ (1+D^3)*e+(1-D^2)*a+(1+D)*b := by linarith

-- Positive gap at a mixture bounds negative curvature, uniformly even
-- when the distribution being tested does not dominate the base measure.
theorem negative (t h u v gap : ℝ)
    (ht : 0<t) (hu : u ≤ -t) (hv : v ≤ 1)
    (hh : h = (1-t/4)*u + t/4*v)
    (hs : t ≤ 1) (test : 0 ≤ gap+3*(t^2/8)^2*h) :
    3*t^5/128 ≤ gap := by
  have le := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-t/4 by linarith)
  have l : h ≤ -t/2 := by
    linarith [mul_le_mul_of_nonneg_left hv ht.le, mul_le_mul_of_nonneg_left hs ht.le]
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (t^2/8))]

-- The other child has the same lower bound, using the negative part.
theorem centeredIndicator (p a u v : ℝ)
    (mass : p=a*(p+u)) :
    (1-a)*v-a*(0-v)=v ∧ (1-a)^2*p+a^2*u=(1-a)*p := by
  constructor
  · ring
  · have eq := congrArg (fun z : ℝ => a*z) mass
    dsimp at eq
    linarith

theorem budget (d e : ℝ) (he : e ≤ d^3/800) :
    d^3/800 ≤ d^3/400-e := by linarith

end Pulse
#print axioms Pulse.backward
#print axioms Pulse.negative
#print axioms Pulse.centeredIndicator
#print axioms Pulse.budget
