import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Mixed
set_option maxHeartbeats 1200000

-- The three witnesses occupy disjoint sets. Each one is also
-- bounded by the outdegree at the tail of the opposite arc plus an error.
theorem cycle (a b c x y z u v w : ℝ)
    (ha : a ≤ x+u) (hb : b ≤ y+v) (hc : c ≤ z+w)
    (hx : a+b+c ≤ 1-x) (hy : a+b+c ≤ 1-y) (hz : a+b+c ≤ 1-z) :
    4*(a+b+c) ≤ 3 + u+v+w := by linarith

theorem small (q m b : ℝ) (hq : 0 ≤ q) (lo : q ≤ 1/4)
    (hm : 0 ≤ m) (hi : m ≤ 1) (hb : 0 ≤ b) :
    (1-4*q)*(q*m+b)+(8*m-3)*b-16*b^2 + 7/576 ≤
    3*(q-1/3)^2 + (m-1/3)^2 := by
  by_cases h : m ≤ 1/4
  · have h1 : (1-4*q)*q ≤ 1/16 := by nlinarith [sq_nonneg (q-1/8)]
    have h2 : (1-4*q)*q*m ≤ 1/64 := by nlinarith [mul_le_mul_of_nonneg_right h1 hm]
    have h3 : (8*m-2-4*q)*b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hb
    nlinarith [sq_nonneg b, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr lo),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  · let f := fun t : ℝ => 3*(q-1/3)^2 + (t-1/3)^2 -
        (1-4*q)*q*t - (t-1/4-q/2)^2 - 7/576
    have A : 0 ≤ f (1/4) := by
      unfold f
      nlinarith [sq_nonneg (q-1/4)]
    have B : 0 ≤ f 1 := by
      unfold f
      nlinarith [sq_nonneg (q-1/6)]
    have L := mul_nonneg (show 0 ≤ 1-m by linarith) A
    have R := mul_nonneg (show 0 ≤ m-1/4 by linarith) B
    unfold f at L R
    linarith [sq_nonneg (4*b-(m-1/4-q/2))]

theorem row (q m e b u t r : ℝ)
    (hq : 0 ≤ q) (hm : 0 ≤ m) (hi : m ≤ 1)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (cs : b^2 ≤ q*u) (cover : q*e ≤ 2*m*b-u+t)
    (deg : e ≤ q*m+b+r) :
    e-3*b-4*t-r+7/64*(q-1/3)^2 ≤ 3*(q-1/3)^2+(m-1/3)^2 := by
  by_cases lo : q ≤ 1/4
  · have h1 : 4*b^2 ≤ u := by nlinarith [mul_le_mul_of_nonneg_right lo hu]
    have h2 := mul_le_mul_of_nonneg_left deg (show 0 ≤ 1-4*q by linarith)
    nlinarith [small q m b hq lo hm hi hb,mul_nonneg hq hr]
  · have pos : 0 < q := by linarith
    have A : e-3*b-4*t ≤ (m-1/3)^2 := by
      apply le_of_mul_le_mul_left _ pos
      by_cases high : m ≤ 3*q/2
      · nlinarith [mul_nonneg hq (sq_nonneg (m-1/3)),
          mul_le_mul_of_nonneg_right high hb]
      · have B : 2*(m-3*q/2)*b-u ≤ q*(m-3*q/2)^2 := by
          apply le_of_mul_le_mul_left _ pos
          nlinarith [sq_nonneg (b-q*(m-3*q/2))]
        have C : (m-3*q/2)^2 ≤ (m-1/3)^2 := by
          nlinarith [mul_nonneg (show 0 ≤ 3*q/2-1/3 by linarith)
            (show 0 ≤ 2*m-3*q/2-1/3 by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left C hq]
    linarith [sq_nonneg (q-1/3)]

#print axioms cycle
#print axioms small
#print axioms row
end Mixed

namespace Mixed
open Finset
-- Variables T and R count cyclic and noncyclic mixed triangles.
-- H is the integrated excess in the capacities of the three witnesses.
theorem aggregate {V : Type} [Fintype V] (w q m e b T R r : V → ℝ)
    (p C H : ℝ) (pos : ∀ i, 0 ≤ w i)
    (localEst : ∀ i, e i-3*b i-4*(T i+R i)-r i+7/64*(q i-1/3)^2 ≤
      3*(q i-1/3)^2+(m i-1/3)^2)
    (budget : p + C + (2/3)*((∑ i, w i*q i)-1/3) +
      (∑ i, w i*(3*(q i-1/3)^2+(m i-1/3)^2 + 3*b i - e i)) ≤ 5/9)
    (packing : 4*(∑ i, w i*T i) ≤ C+H) :
    p + (2/3)*((∑ i, w i*q i)-1/3) + 7/64*(∑ i, w i*(q i-1/3)^2) ≤
      5/9 + H + 4*(∑ i, w i*R i) + ∑ i, w i*r i := by
  have a := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (localEst i) (pos i))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at a budget
  simp only [show ∀ i, w i*(4*T i) = 4*(w i*T i) from fun _ => by ring,
    show ∀ i, w i*(4*R i) = 4*(w i*R i) from fun _ => by ring,
    show ∀ i, w i*(7/64*(q i-1/3)^2) = 7/64*(w i*(q i-1/3)^2) from fun _ => by ring] at a
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at a
  linarith
#print axioms aggregate
end Mixed
