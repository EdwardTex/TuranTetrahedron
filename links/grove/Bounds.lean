import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Grove
-- e is twice the number of edges divided by the square of the original order.
noncomputable def curve (s q : ℝ) := 2*s^2 - 8*s*q + 10*q^2

theorem smallCap (s q e : ℝ) (hq : 0 ≤ q) (low : 5*q ≤ 2*s)
    (sparse : e ≤ s*q) : e ≤ curve s q := by
  unfold curve
  nlinarith [mul_nonneg (show 0 ≤ s - 2*q by linarith) (sub_nonneg.mpr low)]

theorem price (s q a : ℝ) (size : s ≤ 1)
    (range : a ≤ q) (cap : 2*q ≤ s) :
    curve s q ≤ curve s a + 2*(q-a) := by
  unfold curve
  nlinarith [mul_nonneg (sub_nonneg.mpr range)
    (show 0 ≤ 2+8*s-10*(q+a) by linarith)]

-- With c at most a third, the two bounds on the two parts close exactly.
theorem low (p c e z err : ℝ)
    (mass : p ≤ e + 2*z - c^2 + err) (clique : z ≤ c*(1-c))
    (rest : e ≤ curve (1-c) (1/3)) :
    p + (1/3-c)^2 ≤ 5/9 + err := by
  unfold curve at rest
  linarith

theorem high (p c e z err : ℝ)
    (mass : p ≤ e + 2*z - c^2 + err) (clique : z ≤ c*(1-1/3))
    (rest : e ≤ (1-c)^2/2) :
    p + (1/3-c)^2/2 ≤ 5/9 + err := by linarith

-- The common-neighbour exclusion on adjacent vertices in a proposed link.
theorem unit (f g h : Bool) (safe : f = true → g = true → h = false) :
    (if f then 1 else 0 : ℕ) + (if h then 1 else 0 : ℕ) ≤
      1 + if f != g then 1 else 0 := by
  cases f <;> cases g <;> cases h <;> simp_all

-- A simultaneous replacement at b mass of pivot vertices, after erasing
-- edges inside a proposed independent set and within the pivot vertices.
theorem batch (q d b cost : ℝ) (bpos : 0 < b)
    (result : 2*b*(q-b) ≤ 2*b*d + cost) :
    q ≤ d+b+cost/(2*b) := by
  apply sub_le_iff_le_add'.mp
  rw [le_div_iff₀ (by positivity : 0 < 2*b)]
  linarith

#print axioms low
#print axioms high
#print axioms price
#print axioms smallCap
#print axioms unit
#print axioms batch
end Grove

namespace Grove
-- u is the minimum codegree at the designated root, m the global minimum.
theorem separation (c u m e z delta : ℝ)
    (hi : 0 < delta) (small : c < 1/3)
    (mantel : e ≤ (1-c)^2/2)
    (bound : e ≤ curve (1-c) (1/3) + 2*(u-1/3))
    (strong : z ≤ c*(1-c)) (globalCap : z ≤ c*(1-m))
    (nonneg : 0 ≤ c)
    (mass : 5/9+delta ≤ e + 2*z - c^2) :
    u > 1/3+delta/2 ∧ m < 1/3-3*delta/2 ∧ u-m > 2*delta := by
  unfold curve at bound
  have h₁ : u > 1/3+delta/2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr small)]
  have h₂ : m < 1/3-3*delta/2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h nonneg,
      mul_lt_mul_of_pos_right small hi, sq_nonneg (1/3-c)]
  exact ⟨h₁, h₂, by linarith⟩
#print axioms separation
end Grove
