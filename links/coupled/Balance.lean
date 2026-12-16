import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Coupled
open Finset
set_option maxHeartbeats 900000

-- A perturbation with zero row integrals costs no quadratic energy.
theorem rowCost {ι : Type} [Fintype ι] (b : ι → ℝ)
    (h : ∑ i, b i = 0) : ∑ i, ∑ j, b i*b j = 0 := by
  simp only [← mul_sum, h, mul_zero, sum_const_zero]

-- Point degrees agree before and after the flat change.
theorem swap (m X Y : ℝ) (hm : 0 < m) (h : m*X-m*Y=0) : X=Y := by
  rw [← mul_sub] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hm.ne')

theorem cut (p : ℝ) (h : -p=1-p) : False := by linarith

-- Shared labels leave the integral of a row rule unchanged.
theorem reuse {ι : Type} [Fintype ι] (p : ι → ℝ) (T : ι → ι → ℝ)
    (hp : ∑ a, p a = 1) (h : ∀ a b, T a b = T a a) :
    ∑ a, ∑ b, p a*p b*T a b = ∑ a, p a*T a a := by
  apply sum_congr rfl
  intro a _
  simp_rw [h a]
  rw [← sum_mul, ← mul_sum, hp, mul_one]

variable {ι : Type} [Fintype ι]

-- The two link tests use opposite external signs.
theorem lost (w p : ℝ) (v X Z : ι → ℝ)
    (h : w*p + ∑ j, v j*Z j*(1-X j) ≤ ∑ j, v j*Z j) :
    w*p ≤ ∑ j, v j*Z j*X j := by
  simp only [mul_sub, mul_one, sum_sub_distrib] at h
  linarith

theorem budget (w p : ℝ) (v x y z t : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (l : w*p ≤ ∑ j, v j*t j*x j)
    (r : w*(1-p) ≤ ∑ j, v j*z j*y j) :
    w ≤ ∑ j, v j*(x j+y j) ∧ w ≤ ∑ j, v j*(z j+t j) := by
  have base : w ≤ ∑ j, (v j*t j*x j+v j*z j*y j) := by
    rw [sum_add_distrib]
    linarith
  constructor
  · refine base.trans (sum_le_sum fun j _ => ?_)
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hv j) (ht j).2) (hx j).1)
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hv j) (hz j).2) (hy j).1)
  · refine base.trans (sum_le_sum fun j _ => ?_)
    rw [add_comm (z j), mul_add]
    exact add_le_add
      (mul_le_of_le_one_right (mul_nonneg (hv j) (ht j).1) (hx j).2)
      (mul_le_of_le_one_right (mul_nonneg (hv j) (hz j).1) (hy j).2)

-- At equality every external weight equals w. The late sign budget
-- bounds each z and t by one half.
theorem half (w : ℝ) (z : ι → ℝ) (hw : 0 < w) (hz : ∀ i, 0 ≤ z i)
    (total : ∑ i, w*z i = w/2) : ∀ i, z i ≤ 1/2 := by
  intro i
  have h : w*z i ≤ ∑ j, w*z j :=
    single_le_sum (f := fun j => w*z j)
      (fun j _ => mul_nonneg hw.le (hz j)) (mem_univ i)
  apply le_of_mul_le_mul_left _ hw
  linarith

theorem impossible (w p : ℝ) (x y z t : ι → ℝ) (hw : 0 < w)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (ht : ∀ i, 0 ≤ t i)
    (early : ∑ i, w*(x i+y i) = w)
    (late : ∑ i, w*z i = w/2) (other : ∑ i, w*t i = w/2)
    (l : w*p ≤ ∑ j, w*t j*x j) (r : w*(1-p) ≤ ∑ j, w*z j*y j) : False := by
  have h : ∑ j, (w*t j*x j+w*z j*y j) ≤ ∑ j, w*(x j+y j)*(1/2) := by
    refine sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (half w t hw ht other j) hw.le) (hx j)
    have b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (half w z hw hz late j) hw.le) (hy j)
    linarith
  rw [sum_add_distrib, ← sum_mul, early] at h
  linarith

theorem three (a b c A B C : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (sum : a+b+c=1) (la : 2*a ≤ A) (lb : 2*b ≤ B) (lc : 2*c ≤ C)
    (cap : a*A+b*B+c*C ≤ 1-(a^2+b^2+c^2)) :
    a=1/3 ∧ b=1/3 ∧ c=1/3 ∧ A=2*a ∧ B=2*b ∧ C=2*c := by
  have aa := mul_le_mul_of_nonneg_left la ha.le
  have bb := mul_le_mul_of_nonneg_left lb hb.le
  have cc := mul_le_mul_of_nonneg_left lc hc.le
  have hh := congrArg (fun x : ℝ => x^2) sum
  dsimp at hh
  have h : (a-b)^2+(a-c)^2+(b-c)^2 ≤ 0 := by linarith
  have ab : a=b := by
    by_contra ne
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne), sq_nonneg (a-c), sq_nonneg (b-c)]
  have ac : a=c := by
    by_contra ne
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne), sq_nonneg (a-b), sq_nonneg (b-c)]
  have ea : a=1/3 := by linarith
  subst b; subst c; rw [ea] at la lb lc cap ⊢
  exact ⟨rfl,rfl,rfl,by linarith,by linarith,by linarith⟩

#print axioms rowCost
#print axioms swap
#print axioms cut
#print axioms reuse
#print axioms lost
#print axioms budget
#print axioms half
#print axioms impossible
#print axioms three
end Coupled
