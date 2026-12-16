import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Plane
open Finset
variable {ι : Type} [Fintype ι]

-- For the active column its column mean equals the active row mean.
-- Each individual deficit from one half is nonnegative.
theorem column (p g : ι → ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∑ i, p i = 1) (hg : ∀ i, g i ≤ 1/2)
    (hcol : ∑ i, p i * g i = 1/2) :
    ∀ i, g i = 1/2 := by
  have hz : ∑ i, p i * (1/2-g i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, hcol]
    linarith
  have he := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (hp i).le (sub_nonneg.mpr (hg i)))).mp hz
  intro i
  have eq1 := (mul_eq_zero.mp (he i (mem_univ i))).resolve_left (hp i).ne'
  exact (sub_eq_zero.mp eq1).symm

-- If row and column averages coincide and each is 0 or 1,
-- the table must be constant.
theorem margins (p : ι → ℝ) (M : ι → ι → ℝ) (f : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (lo : ∀ i j, 0 ≤ M i j) (hi : ∀ i j, M i j ≤ 1)
    (row : ∀ i, ∑ j, p j*M i j = f i)
    (col : ∀ j, ∑ i, p i*M i j = f j)
    (bits : ∀ i, f i = 0 ∨ f i = 1) (avg : ∑ i, p i*f i = 1/2) :
    False := by
  have z : ∃ j, f j = 0 := by
    by_contra! h
    have hx : ∀ j, f j = 1 := fun j => (bits j).resolve_left (h j)
    simp only [hx, mul_one, hs] at avg
    linarith
  have o : ∃ i, f i = 1 := by
    by_contra! h
    have hx : ∀ j, f j = 0 := fun j => (bits j).resolve_right (h j)
    simp only [hx, mul_zero, sum_const_zero] at avg
    linarith
  obtain ⟨j,hj⟩ := z
  obtain ⟨i,hi'⟩ := o
  have a := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun k _ => mul_nonneg (hp k).le (lo k j))).mp ((col j).trans hj)
  have b : ∑ k, p k*(1-M i k) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hs, row, hi', sub_self]
  have c := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun k _ => mul_nonneg (hp k).le (sub_nonneg.mpr (hi i k)))).mp b
  have h0 := (mul_eq_zero.mp (a i (mem_univ i))).resolve_left (hp i).ne'
  have h1 := (mul_eq_zero.mp (c j (mem_univ j))).resolve_left (hp j).ne'
  linarith
#print axioms column
#print axioms margins
end Plane
