import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ExactRows
set_option maxHeartbeats 800000
def cube (a : ℝ) := a*(a-1)*(a-2)
def pairs (a : ℝ) := a*(a-1)

theorem count (k s t : ℝ) :
    let a := k+s
    let b := k+t
    let c := k-s-t
    (cube (3*k)-cube a-cube b-cube c)/3 -
      ((2*k-2)*(a*b+b*c+c*a) - 3*k*(k^2-k)) =
      5*k^3-3*k^2+s*t*(s+t) := by
  dsimp [cube]
  ring

theorem shift (k q : ℝ) :
    pairs q = (q-k)*(q-k+1)+(2*k-2)*q-(k^2-k) := by unfold pairs; ring

theorem cap (s t l : ℝ) (h : s+t=l) (hl : 0 ≤ l) : s*t*l ≤ l^3/4 := by
  rw [← h] at *
  nlinarith [mul_nonneg hl (sq_nonneg (s-t))]

noncomputable def f (r : ℝ) := r*(r-1)*(2*r-1)/3
theorem step (r : ℝ) : f (r+1) = f r + 2*r^2 := by unfold f; ring
theorem inc (r s : ℝ) (h : 1 ≤ s) (k : s ≤ r) : f s ≤ f r := by
  have g : 0 ≤ r-s := by linarith
  have a : 0 ≤ s-1 := by linarith
  unfold f
  nlinarith only [mul_nonneg g (sq_nonneg (s-1)), pow_nonneg g 3,
    mul_nonneg (sq_nonneg (r-s)) a, mul_nonneg g a, sq_nonneg (r-s), g]

theorem acyclic (l : ℝ) (h : 3 ≤ l) : l^3/4 < f l := by
  have g : 0 ≤ l-3 := by linarith
  unfold f
  nlinarith only [g, pow_nonneg g 3, sq_nonneg (l-3)]

theorem small (l : ℝ) (h : 6 ≤ l) : l^3/4 < f (l-1) := by
  have g : 0 ≤ l-6 := by linarith
  unfold f
  nlinarith only [g, pow_nonneg g 3, sq_nonneg (l-6)]

theorem large (l : ℝ) (h : 9 ≤ l) : l^3/4 < f ((5*l-3)/6) + 2 := by
  have g : 0 ≤ l-9 := by linarith
  unfold f
  nlinarith only [g, pow_nonneg g 3, sq_nonneg (l-9)]

theorem few (l : Nat) (h : l = 3 ∨ l = 4 ∨ l = 5) :
    l*(l*l/4) < 4*(l-1)*(l-2)+2 ∧
    l*(l*l/4) < l*(l-1)+(l-1)*(l-2)+2 ∧
    l*(l*l/4) < l*(l-1)+4*(l-2)*(l-3)+2 := by
  rcases h with rfl|rfl|rfl <;> decide

#print axioms count
#print axioms shift
#print axioms cap
#print axioms step
#print axioms inc
#print axioms acyclic
#print axioms small
#print axioms large
#print axioms few
end ExactRows
