import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Quartet
noncomputable section
set_option maxHeartbeats 800000

theorem distinct (k h d e c a : ℝ) (ext : h=d+e) (common : c=2*k-h)
    (formula : 2*a+(2*k-2*c)+4*k+2*(k-1)*e = 2*k^2 + 2*k*h) :
    a = (k-1)*(k+d) := by
  rw [common,ext] at formula
  linear_combination formula/2

-- Switching the status of a triple changes the four-set parity.
theorem switch (p : Bool) (changes : Nat) :
    ((p != (changes%2 == 1)) = true) ↔
      (p = false ∧ changes%2=1) ∨ (p = true ∧ changes%2=0) := by
  cases p <;> simp

theorem estimates (p bad latin : ℝ) (dense : 5/9 ≤ p)
    (size : 27*p ≤ 14+4*latin+13*bad)
    (collision : latin^2 ≤ 4*bad) :
    1/100 < bad := by
  by_contra! h
  have lo : 1/5 < latin := by linarith
  nlinarith

theorem criterion (bad lines odd mixed δ : ℝ)
    (positive : 1/100 < bad) (union : bad ≤ 27*lines+9*odd)
    (test : 9*δ*odd ≤ mixed+12*lines)
    (upper : δ ≤ 4/9) (hl : 0 ≤ lines) (hm : 0 ≤ mixed) :
    δ ≤ 100*mixed + 2400*lines := by
  by_cases d : δ ≤ 0
  · linarith
  have h : δ/100 ≤ 27*δ*lines + 9*δ*odd := by
    nlinarith [mul_nonneg (sub_nonneg.mpr union) (le_of_not_ge d)]
  nlinarith [mul_nonneg (sub_nonneg.mpr upper) hl]

-- A good triple with >14 entries has no lines of weight one.
theorem surplus (s r : ℕ) (even : s%2=0)
    (bounds : 14<s ∧ s≤18)
    (full : 18-s = r) (m : r = 0 ∨ r ≥ 4) :
    s = 18 := by omega

-- The two arrays must attain the cap on every one of nine cells.
theorem saturation (a b : ℕ) (lo : 12 ≤ a) (lo' : 12 ≤ b)
    (hi : a+b ≤ 3*2+6*3) : a=12 ∧ b=12 ∧ a+b=24 := by omega

#print axioms distinct
#print axioms switch
#print axioms estimates
#print axioms criterion
#print axioms surplus
#print axioms saturation
end
end Quartet

namespace Quartet
-- The conditional variance price for a failed pair congruence.
theorem mixCost (mix both swap err : ℝ)
    (order : 2*mix ≤ both) (path : both ≤ 2*swap)
    (block : swap ≤ 6*err) : mix ≤ 6*err := by linarith

-- For each root, k counts its faces on two random rows.
theorem atRoot (k : ℕ) (h : k ≤ 9) :
    k ≤ 5 + (if k = 6 then 1 else 0) + 4*(if 7 ≤ k then 1 else 0) := by
  split_ifs <;> omega

theorem diagonal (q : ℝ) (h : 2/9 + 2*q/3 ≤ 2*q*(1-q)) : q=1/3 := by
  nlinarith [sq_nonneg (q-1/3)]
#print axioms mixCost
#print axioms atRoot
#print axioms diagonal
end Quartet
