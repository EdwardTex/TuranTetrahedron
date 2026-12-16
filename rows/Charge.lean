import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Charge
noncomputable section
open Finset
variable {I : Type} [Fintype I]
def E (w f : I → ℝ) := ∑ x, w x * f x
lemma const (w : I → ℝ) (hw : ∑ x, w x = 1) (a : ℝ) :
    E w (fun _ => a) = a := by rw [E, ← sum_mul, hw, one_mul]
lemma add (w f g : I → ℝ) :
    E w (fun i => f i + g i) = E w f + E w g := by
  simp only [E,mul_add,sum_add_distrib]
lemma mono (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {f g : I → ℝ}
    (h : ∀ i, f i ≤ g i) : E w f ≤ E w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
lemma swap (w : I → ℝ) (f : I → I → ℝ) :
    E w (fun x => E w (f x)) = E w (fun y => E w fun x => f x y) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cost (w : I → ℝ) (f : I → I → I → ℝ) :=
  E w fun x => E w fun z => E w fun y => f x z y

/-- x and z have the same color; y and t have the other color.
f x z y charges an absent xzy to the arc x → y.
g y t z charges an absent ytz to the reverse-color arc y → z. -/
theorem cycles (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1)
    (f g : I → I → I → ℝ) (C : I → I → I → I → ℝ)
    (point : ∀ x z y t, C x z y t ≤ f x z y + f z x t + g y t z + g t y x) :
    (E w fun x => E w fun z => E w fun y => E w fun t => C x z y t) ≤
    2*(cost w f + cost w g) := by
  have H := mono w hw fun x => mono w hw fun z => mono w hw fun y =>
    mono w hw fun t => point x z y t
  simp only [add, const w sum] at H
  have reverse (a : I → I → I → ℝ) :
      (E w fun x => E w fun z => E w fun y => a z x y) = cost w a :=
    swap w (fun x z => E w fun y => a z x y)
  have rotate (a : I → I → I → ℝ) :
      (E w fun x => E w fun y => E w fun t => a y t x) = cost w a := by
    rw [swap w (fun x y => E w fun t => a y t x)]
    simp_rw [swap w (fun x t => a _ t x)]
    rfl
  have flip (a : I → I → I → ℝ) :
      (E w fun x => E w fun y => E w fun t => a t y x) = cost w a := by
    simp_rw [swap w (fun y t => a t y _)]
    exact rotate a
  rw [reverse f, rotate g, flip g] at H
  change _ ≤ cost w f + cost w f + cost w g + cost w g at H
  linarith

/-- x,z,r have the same color and y is a common target of x and z. -/
theorem common (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (sum : ∑ i, w i = 1)
    (f : I → I → I → ℝ) (C : I → I → I → I → ℝ)
    (point : ∀ x z r y, C x z r y ≤ f x z y + f x r y + f z r y) :
    (E w fun x => E w fun z => E w fun r => E w fun y => C x z r y) ≤
    3*cost w f := by
  have H := mono w hw fun x => mono w hw fun z => mono w hw fun r =>
    mono w hw fun y => point x z r y
  simp only [add, const w sum] at H
  change _ ≤ cost w f + cost w f + cost w f at H
  linarith

#print axioms cycles
#print axioms common
end
end Charge
