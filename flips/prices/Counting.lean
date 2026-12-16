import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace CyclePrice
open Finset

-- On an old face each charged arrow has no continuation in that face.
-- The three bits record arcs x→y, y→t, t→x, with 2 for the reverse.
def each (p : Nat → Bool) := p 0 && p 1 && p 2
def target (a c : Nat) := (c == 1 || a == 2) && (a != 1 && c != 2)
def unique (a b c : Nat) :=
  let free := !((a == 1 && c == 2) || (b == 1 && a == 2) || (c == 1 && b == 2))
  !free || ([target a c,target b a,target c b].count true ≤ 1)
theorem oneHead : (each fun a => each fun b => each fun c => unique a b c) = true := by
  decide +kernel

variable {I J : Type} [Fintype I] [Fintype J]
theorem charge (w : I → J → ℕ) (p c : ℕ)
    (pay : ∀ i, p ≤ ∑ j, w i j)
    (cap : ∀ j, ∑ i, w i j ≤ c) :
    Fintype.card I * p ≤ Fintype.card J * c := by
  have h := sum_le_sum (s := univ) (fun i _ => pay i)
  rw [sum_comm] at h
  have g := h.trans (sum_le_sum (s := univ) (fun j _ => cap j))
  simpa using g

theorem localPolynomial (n a b c : ℕ) (ha : a ≤ 3) (hb : b ≤ 17) (hc : c ≤ 24) :
    a*n^2 + b*n + c ≤ (n+3)*(3*n+8) := by
  nlinarith [Nat.mul_le_mul_right (n^2) ha, Nat.mul_le_mul_right n hb]

theorem sharpRatio (w : I → J → ℕ) (n : ℕ)
    (pay : ∀ i, 3*(n+3)^2 ≤ ∑ j, w i j)
    (cap : ∀ j, ∑ i, w i j ≤ (n+3)*(3*n+8)) :
    (3*(n+3))*Fintype.card I + Fintype.card J ≤ 3*(n+3)*Fintype.card J := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+3 by omega)
  nlinarith [charge w _ _ pay cap]

theorem localGap (a b m d : ℕ) (ha : a+b ≤ 5) (hb : b ≤ 4) (hd : d ≤ m) :
    a*(m-d) + b*m + d ≤ 5*m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk,Nat.add_sub_cancel_left]
  nlinarith [Nat.mul_le_mul_right k ha, Nat.mul_le_mul_right d hb]

theorem rankEstimate (m : ℕ) (d : J → ℕ)
    (tail : ∀ j, #{k | d k ≤ d j} ≤ 1386*m^2*d j) :
    (Fintype.card J)^2 ≤ 2772*m^2 * ∑ j, d j := by
  let p := fun (j k : J) => if d k ≤ d j then 1 else (0 : ℕ)
  have a : ∀ j k, 1 ≤ p j k + p k j := by
    intro j k
    unfold p
    split <;> split <;> omega
  have h := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun k _ => a j k
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun j k => p k j)] at h
  have u (j : J) : (∑ k, p j k) ≤ 1386*m^2*d j := by
    simpa [p,sum_boole] using tail j
  have v := sum_le_sum (s := univ) fun j _ => u j
  rw [← Finset.mul_sum] at v
  simp at h
  nlinarith

#print axioms rankEstimate
theorem bulk (w : I → J → ℕ) (m : ℕ) (d : J → ℕ)
    (pay : ∀ i, 5*m ≤ ∑ j, w i j)
    (cap : ∀ j, (∑ i, w i j) + d j ≤ 5*m)
    (rank : (Fintype.card J)^2 ≤ 2772*m^2 * ∑ j, d j) :
    13860*m^3 * Fintype.card I + (Fintype.card J)^2 ≤
      13860*m^3 * Fintype.card J := by
  have h := sum_le_sum (s := univ) (fun i _ => pay i)
  have g := sum_le_sum (s := univ) (fun j _ => cap j)
  rw [sum_comm] at h
  rw [sum_add_distrib] at g
  have t := le_trans (Nat.add_le_add_right h (∑ j, d j)) g
  simp at t
  nlinarith [Nat.mul_le_mul_left (2772*m^2) t]

#print axioms oneHead
#print axioms sharpRatio
#print axioms localPolynomial
#print axioms localGap
#print axioms bulk
end CyclePrice
