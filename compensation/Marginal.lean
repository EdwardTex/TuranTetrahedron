import Anchors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
namespace Budget
noncomputable section
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (q : V → Fin 3 → ℝ)
def law (f : V → Fin 3) := ∏ x, q x (f x)
omit [DecidableEq V] in
lemma lawPos (nn : ∀ i j, 0 ≤ q i j) (f : V → Fin 3) : 0 ≤ law q f :=
  prod_nonneg fun i _ => nn i _
lemma lawMass (hq : ∀ i, ∑ j, q i j = 1) : ∑ f, law q f = 1 := by
  simp only [law,← Fintype.prod_sum q,hq,prod_const_one]

def tag (x : V) (a : Fin 3) (i : V) (j : Fin 3) : ℝ :=
  if i = x then (if j = a then 1 else 0) else 1

lemma marginal (hq : ∀ i, ∑ j, q i j = 1)
    (x y z : V) (h : x ≠ y) (k : y ≠ z) (l : z ≠ x) (a b c : Fin 3) :
    (∑ f : V → Fin 3, if f x = a ∧ f y = b ∧ f z = c then law q f else 0) =
    q x a * q y b * q z c := by
  let r := fun i j => q i j * tag x a i j * tag y b i j * tag z c i j
  have t : ∀ i, (∑ j, r i j) = (if i = x then q i a else 1) *
      (if i = y then q i b else 1) * (if i = z then q i c else 1) := by
    intro i
    by_cases u : i = x
    · subst i; simp [r,tag,h,Ne.symm l]
    by_cases v : i = y
    · subst i; simp [r,tag,Ne.symm h,k]
    by_cases w : i = z
    · subst i; simp [r,tag,l,Ne.symm k]
    simp [r,tag,u,v,w,hq]
  have u := Fintype.prod_sum r
  rw [← show (∑ f : V → Fin 3, ∏ i, r i (f i)) =
        ∑ f : V → Fin 3, if f x = a ∧ f y = b ∧ f z = c then law q f else 0 by
    refine sum_congr rfl fun f _ => ?_
    simp only [r,prod_mul_distrib,tag,prod_ite_eq',mem_univ,if_true,law]
    by_cases e : f x = a <;> by_cases d : f y = b <;> by_cases g : f z = c <;>
      simp [e,d,g], ←u]
  simp only [t,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
#print axioms marginal
#print axioms lawMass
#print axioms lawPos
end
end Budget
