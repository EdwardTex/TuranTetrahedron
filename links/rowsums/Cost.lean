import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Lagoon

-- d is the sum of the three normalized codegrees at one outside point.
-- a and b are masses of two neighbourhoods, c is the remaining one.
theorem localCost (p a b c d t e r : ℝ)
    (uniform : 3*p ≤ d + r) (parts : d = a+b+c)
    (union : a+b ≤ 1+t) (cap : c ≤ 2/3+e) :
    3*(p-5/9) ≤ t+e+r := by linarith

-- The components of the error r come from deleting the three roots,
-- variation of the remaining sums and the minimum degree estimate.
theorem rowCost (n p lo hi total spare r : ℝ)
    (hn : 0 < n) (bounds : 0 ≤ hi) (variation : hi ≤ lo + r)
    (lower : 3*p*n ≤ total) (upper : total ≤ (n-3)*hi + spare) :
    3*p ≤ lo + r + spare/n := by
  rw [add_comm (lo+r), ← sub_le_iff_le_add, le_div_iff₀ hn]
  nlinarith

-- If z, u and v form a face, a point cannot simultaneously lie in
-- N(u,z), N(v,z) and N(u,v).
theorem overlap (uz vz uv ref : Bool)
    (free : (uz && vz && uv) = false) :
    (uz && vz && ref) = true → (ref && !uv) = true := by
  cases uz <;> cases vz <;> cases uv <;> cases ref <;> simp_all

-- A count k of memberships among m sets pays a quadratic collision cost.
theorem memberships (k : ℕ) : 2*k ≤ 2+k*(k-1) := by
  cases k with
  | zero => decide
  | succ l =>
    simp only [Nat.add_sub_cancel]
    cases l with
    | zero => decide
    | succ u => nlinarith

-- m outside neighbourhoods intersect a reference set in mass at least t-e
-- each, while every pair intersects inside it in mass at most e.
theorem packingCost (m t e s : ℝ) (hm : 0 < m)
    (lower : m*(t-e) ≤ s) (upper : 2*s ≤ 2+m*(m-1)*e) :
    t ≤ 1/m + (m+1)*e/2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hm]
  nlinarith

-- Conditional probabilities of a constant projection onto B and onto C.
theorem repeatCost (p u v e : ℝ) (h : p^2/2 ≤ 54*e+u+v)
    (left : u^2 ≤ 162*e) (right : v^2 ≤ 162*e)
    (pos : 0 ≤ p^2/2 - 54*e) :
    (p^2/2-54*e)^2 ≤ 648*e := by
  have h1 : p^2/2-54*e ≤ u+v := by linarith
  have h2 := mul_self_le_mul_self pos h1
  nlinarith [sq_nonneg (u-v)]

#print axioms localCost
#print axioms rowCost
#print axioms overlap
#print axioms memberships
#print axioms packingCost
#print axioms repeatCost
end Lagoon
