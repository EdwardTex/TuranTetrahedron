import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Width
set_option maxHeartbeats 1200000

-- The row deficits and all missing external incidences share one integral budget.
theorem budget (m k loss missing gain : ℤ)
    (hm : 171 ≤ m) (hk : 0 ≤ k) (hs : k ≤ 9)
    (hl : 0 ≤ loss) (hd : 0 ≤ missing)
    (hg : 0 < gain)
    (count : gain ≤ k*(2*k+1) - m*loss - missing) :
    loss = 0 ∧ missing < m := by
  have cap : k*(2*k+1) ≤ 171 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hk]
  have p : 0 ≤ m*loss := mul_nonneg (by linarith) hl
  have q : loss < 1 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr h)]
  exact ⟨by omega, by linarith⟩

-- Contribution of a single ordered type triple. Tags are selected
-- independently with probabilities a,b,c. Unmarked and one-tag events
-- are unchanged. P,Q,S are the three two-tag decisions.
theorem three (a b c H P Q S R : ℝ) :
    a*b*(1-c)*(P-H) + b*c*(1-a)*(Q-H) + c*a*(1-b)*(S-H) + a*b*c*(R-H)
    = a*b*(P-H)+b*c*(Q-H)+c*a*(S-H)+a*b*c*(R+2*H-P-Q-S) := by ring

-- In a directed tree, s is the total optimized contribution from children.
theorem branch (x y s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : s < 1) :
    27*(1-s)^2*(x^2*y - (1-s)*x^3) ≤ 4*y^3 := by
  have P : 0 ≤ (3*(1-s)*x-2*y)^2 * (3*(1-s)*x+y) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  linarith only [P]

theorem attains (x y s : ℝ) (h : 3*(1-s)*x=2*y) :
    27*(1-s)^2*(x^2*y-(1-s)*x^3) = 4*y^3 := by
  have E : (3*(1-s)*x-2*y)^2*(3*(1-s)*x+y) = 0 := by rw [h]; ring
  linarith only [E]

theorem cycleEdge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x^2*(y-x) ≤ y^3-x^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 2*x+y by linarith)]

#print axioms budget
#print axioms three
#print axioms branch
#print axioms attains
#print axioms cycleEdge
end Width
