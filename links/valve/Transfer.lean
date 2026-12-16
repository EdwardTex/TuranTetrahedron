import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SignedEdit
open Finset
variable {E A : Type} [Fintype E] [Fintype A]

def old (x y z : ℤ) := (1+x)*(1+y)*(1+z)-1
def new (x y : ℤ) := (1+x)*x*(1+y)

theorem original (x y z : ℤ) :
    old x y z + old (-x) (-y) (-z) = 2*(x*y+y*z+z*x) := by
  unfold old
  ring

theorem restored (x y : ℤ) :
    new x y + new (-x) (-y) = 2*(x^2+x*y) := by
  unfold new
  ring

-- The first three arguments give the perturbations at the endpoints of each
-- original unordered face. The last two supply the tail and head of each arc.
def doubleGain (x y z : E → ℤ) (a b : A → ℤ) :=
  2*(∑ i, old (x i) (y i) (z i)) + ∑ j, new (a j) (b j)

theorem necessary (x y z : E → ℤ) (a b : A → ℤ)
    (pos : doubleGain x y z a b ≤ 0)
    (neg : doubleGain (-x) (-y) (-z) (-a) (-b) ≤ 0) :
    2*(∑ i, (x i*y i + y i*z i + z i*x i)) + (∑ j, (a j^2+a j*b j)) ≤ 0 := by
  have o := sum_congr (s₁ := (univ : Finset E)) rfl
    fun i _ => original (x i) (y i) (z i)
  have r := sum_congr (s₁ := (univ : Finset A)) rfl fun i _ => restored (a i) (b i)
  simp only [sum_add_distrib, ← Finset.mul_sum] at o r
  simp only [doubleGain,Pi.neg_apply] at pos neg
  simp only [sum_add_distrib]
  linarith
#print axioms necessary
end SignedEdit
