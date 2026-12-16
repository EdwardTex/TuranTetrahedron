import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SeedGrid
open Finset
-- A flat change in vertex weights produces another optimizer. For a
-- specific pair, the two seed choices have equal average after this change.
theorem conditional (t a b c d : ℝ) (ht : t ≠ 0) (h : a = b)
    (h' : a+t*(c-a) = b+t*(d-b)) : c = d := by
  have : t*(c-d) = 0 := by rw [h] at *; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht)

-- The squared distance of different weak limit centres is at most one.
theorem centres (k m n : ℤ) (h : k+m+n ≤ 3) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    k ≤ 1 := by linarith

-- A unit residual can move at exactly one endpoint.
theorem unitEnd (m n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m+n=1) :
    (m=0 ∧ n=1) ∨ (m=1 ∧ n=0) := by omega

-- In a weighted sum over the third group, removing all orthogonal
-- tails changes the mean by the three pairings below.
theorem removeTail (old new xy_xz xy_yz xz_yz : ℝ)
    (h : old - new = -(xy_xz + xy_yz + xz_yz))
    (a : xy_xz + xy_yz = 0) (b : xz_yz = 0) : old = new := by linarith

-- Corrections from the two types of interactions in a four-column block.
theorem blockValue (a b c d e x y z t u v w r : ℝ)
    (hx : a*z + b*t = -u) (hy : c*z+d*t = -v)
    (hz : a*x + c*y + e*t = -w) (ht : b*x+d*y+e*z = -r) :
    (a*d-b*c)^2*((u*x+v*y+w*z+r*t)/2) =
    (a*d-b*c)*(w*(b*v-d*u)+r*(c*u-a*v)) + e*(b*v-d*u)*(c*u-a*v) := by
  have h₁ : (a*d-b*c)*z = b*v-d*u := by
    linarith [congrArg (fun s => d*s) hx, congrArg (fun s => b*s) hy]
  have h₂ : (a*d-b*c)*t = c*u-a*v := by
    linarith [congrArg (fun s => a*s) hy, congrArg (fun s => c*s) hx]
  have val : (u*x+v*y+w*z+r*t)/2 = w*z+r*t+e*z*t := by
    linarith [congrArg (fun s => x*s) hx, congrArg (fun s => y*s) hy,
      congrArg (fun s => z*s) hz, congrArg (fun s => t*s) ht]
  rw [val, ← h₁, ← h₂]
  ring

section
variable {ι : Type} [Fintype ι]
def bil (A : ι → ι → ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ i, p i * ∑ j, A i j * q j
def dot (l p : ι → ℝ) : ℝ := ∑ i, p i * l i
noncomputable def value (c : ℝ) (l : ι → ℝ) (A : ι → ι → ℝ) (p : ι → ℝ) :=
  c + dot l p + bil A p p / 2
def critical (l : ι → ℝ) (A : ι → ι → ℝ) (p : ι → ℝ) :=
  ∀ i, (∑ j, A i j * p j) = -l i

theorem swap (A : ι → ι → ℝ) (p q : ι → ℝ) (s : ∀ i j, A i j = A j i) :
    bil A p q = bil A q p := by
  unfold bil
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [s i j]
  ring

theorem reduce (l p q : ι → ℝ) (A : ι → ι → ℝ) (h : critical l A q) :
    bil A p q = -dot l p := by
  unfold bil dot
  simp_rw [show ∀ i, (∑ j, A i j * q j) = -l i from h, mul_neg, sum_neg_distrib]

theorem half (c : ℝ) (l p : ι → ℝ) (A : ι → ι → ℝ) (h : critical l A p) :
    2*(value c l A p - c) = dot l p := by
  unfold value
  rw [reduce l p p A h]
  ring

theorem criticalValue (c : ℝ) (l p q : ι → ℝ) (A : ι → ι → ℝ)
    (s : ∀ i j, A i j = A j i) (hp : critical l A p) (hq : critical l A q) :
    value c l A p = value c l A q := by
  have eq := swap A p q s
  rw [reduce l p q A hq, reduce l q p A hp] at eq
  linarith [half c l p A hp, half c l q A hq]
end
#print axioms conditional
#print axioms centres
#print axioms unitEnd
#print axioms removeTail
#print axioms blockValue
#print axioms criticalValue
end SeedGrid

namespace SeedGrid
open Finset
-- The endpoint orthogonality identities in (6) imply that every
-- individual root retains its weighted degree. No symmetry in y,z needed.
theorem fixedRoot {Y Z : Type} [Fintype Y] [Fintype Z]
    (u : Y → ℝ) (v : Z → ℝ) (old new A B C : Y → Z → ℝ)
    (diff : ∀ y z, old y z - new y z = -(A y z + B y z + C y z))
    (a : ∀ y, ∑ z, v z * A y z = 0)
    (b : ∀ y, ∑ z, v z * B y z = 0)
    (c : ∀ z, ∑ y, u y * C y z = 0) :
    (∑ y, u y * ∑ z, v z * old y z) = ∑ y, u y * ∑ z, v z * new y z := by
  have zero : (∑ y, u y * ∑ z, v z * C y z) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have swap : ∀ y z, u y * (v z * C y z) = v z * (u y * C y z) :=
      fun _ _ => by ring
    simp_rw [swap, ← mul_sum, c, mul_zero, sum_const_zero]
  have row (y : Y) : (∑ z, v z * old y z) - (∑ z, v z * new y z) =
      -(∑ z, v z * C y z) := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub, diff, mul_neg, mul_add, sum_neg_distrib,
      sum_add_distrib, a, b, zero_add]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, row, mul_neg, sum_neg_distrib, zero, neg_zero]
#print axioms fixedRoot
end SeedGrid
