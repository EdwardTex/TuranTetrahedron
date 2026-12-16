import Wave
namespace Budget
open Finset
lemma localInteger (a b c : ℤ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    -4*(a*b+b*c+c*a) ≤ |a-b|+|b-c|+|c-a| := by
  have h : ∀ z : ℤ, -1 ≤ z ∧ z ≤ 1 → z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases h a ha with rfl|rfl|rfl <;> rcases h b hb with rfl|rfl|rfl <;>
    rcases h c hc with rfl|rfl|rfl <;> decide

lemma absSquare (a : ℤ) : |a| ≤ a^2 := by
  rcases lt_trichotomy a 0 with h|h|h
  · rw [abs_of_neg h]
    have t := mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a-1 by omega)
    linarith
  · simp [h]
  · rw [abs_of_pos h]
    have t := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-1 by omega)
    linarith

theorem cycleInteger {I : Type} [Fintype I] (P : I → ℤ) (shift : Equiv.Perm I) :
    ∑ i, |P (shift i) - P i| ≤ 2 * ∑ i, (P i)^2 := by
  have h : ∀ a b : ℤ, |a-b| ≤ a^2 + b^2 := by
    intro a b
    exact (abs_sub a b).trans (add_le_add (absSquare a) (absSquare b))
  have r := sum_le_sum (s := univ) fun i _ => h (P (shift i)) (P i)
  have e : (∑ i, (P (shift i))^2) = ∑ i, (P i)^2 :=
    Equiv.sum_comp shift (fun i => (P i)^2)
  rw [sum_add_distrib,e,←two_mul] at r
  exact r

theorem integerBound {I : Type} [Fintype I] (a b c : I → ℤ) (P2 : ℤ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (diff : ∑ i, (|a i-b i|+|b i-c i|+|c i-a i|) ≤ 2*P2) :
    -P2 - 2*∑ i, (a i*b i+b i*c i+c i*a i) ≤ 0 := by
  have h := sum_le_sum (s := univ) fun i _ => localInteger _ _ _ (ha i) (hb i) (hc i)
  rw [←mul_sum] at h
  linarith only [h,diff]
#print axioms integerBound
#print axioms cycleInteger
end Budget

namespace Budget
open Finset
lemma signBox (a b c : ℝ) (ha : a = -1 ∨ a = 1)
    (hb : b = -1 ∨ b = 1) (hc : c = -1 ∨ c = 1) :
    -2*(a*b+b*c+c*a) - ((a-b)^2+(b-c)^2+(c-a)^2)/4 ≤ 0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> norm_num

theorem cutBound {I : Type} [Fintype I] (a b c cost : I → ℝ) (P2 : ℝ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (cuts : ∀ i, (cost i = 0 ∧ (a i = -1 ∨ a i = 1) ∧ (b i = -1 ∨ b i = 1) ∧
      (c i = -1 ∨ c i = 1)) ∨ cost i = 1/2)
    (diff : ∑ i, ((a i-b i)^2+(b i-c i)^2+(c i-a i)^2) ≤ 4*P2) :
    -P2 - 2*∑ i, (a i*b i+b i*c i+c i*a i) ≤ ∑ i, cost i := by
  have h := sum_le_sum (s := univ) (f := fun i =>
      -2*(a i*b i+b i*c i+c i*a i) - ((a i-b i)^2+(b i-c i)^2+(c i-a i)^2)/4)
      (g := cost) (by
        intro i _
        rcases cuts i with ⟨e,r,s,t⟩|e
        · rw [e]; exact signBox _ _ _ r s t
        · rw [e]; exact oneBox _ _ _ (ha i) (hb i) (hc i))
  simp only [sum_sub_distrib,←mul_sum,div_eq_mul_inv,←sum_mul] at h
  linarith only [h,diff]

lemma twoPartialGain (k : ℝ) :
    (-2*k + 2*k) + (k-1) - (k-1)/2 = (k-1)/2 := by ring
#print axioms cutBound
#print axioms twoPartialGain
end Budget
