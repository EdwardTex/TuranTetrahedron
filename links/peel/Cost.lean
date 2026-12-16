import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Peel
open Finset

-- f is the link adjacency matrix. Each missing ordered pair has unit capacity.
-- A seed row asks for k-1, all other rows ask for twice that amount.
open scoped Classical
theorem linkBound {V : Type} [Fintype V] (k : ℝ)
    (f pay : V → V → ℝ) (seed loss : V → ℝ)
    (size : (Fintype.card V : ℝ) = 3*k-1)
    (seedSize : ∑ i, seed i = 2*k)
    (budget : ∀ i j, pay i j + pay j i + f i j + f j i ≤
       2 - (if i = j then (2 : ℝ) else 0))
    (rows : ∀ i, (2-seed i)*(k-1) ≤ (∑ j, pay i j) + loss i) :
    ∑ i, ∑ j, f i j ≤ 5*k^2-3*k + ∑ i, loss i := by
  classical
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => budget i j))
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_ite_eq, mem_univ, if_true, size] at h
  rw [show (∑ i, ∑ j, pay j i) = ∑ i, ∑ j, pay i j from sum_comm,
      show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from sum_comm] at h
  have r := sum_le_sum (s := univ) (fun i _ => rows i)
  rw [← sum_mul, sum_sub_distrib, seedSize, sum_const, card_univ, nsmul_eq_mul,
      size, sum_add_distrib] at r
  linarith

theorem cloneBound (k total degree gap loss : ℝ) (hk : 0 < k)
    (clone : 6*total ≤ 3*k*(degree+gap))
    (link : degree ≤ 5*k^2-3*k+loss) :
    2*total ≤ 5*k^3 - 3*k^2 + k*(loss+gap) := by
  nlinarith [mul_le_mul_of_nonneg_left link hk.le]

theorem stuck (a b k t : ℤ) (ha : a ≤ k) (hb : b ≤ k)
    (need : 2*k+t-(a+b) < k-1) : t+2 ≤ a ∧ t+2 ≤ b := by omega

#print axioms linkBound
#print axioms cloneBound
#print axioms stuck
end Peel
