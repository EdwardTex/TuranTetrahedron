import Budget
namespace Budget
noncomputable section

lemma oneBox (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1) :
    -2*(a*b+b*c+c*a) - ((a-b)^2+(b-c)^2+(c-a)^2)/4 ≤ 1/2 := by
  have u := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1+a)
    (by linarith : 0 ≤ 1+b)) (by linarith : 0 ≤ 1+c)
  have v := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-a)
    (by linarith : 0 ≤ 1-b)) (by linarith : 0 ≤ 1-c)
  linarith only [u,v,sq_nonneg (a+b+c)]

lemma differenceBound (a b : ℝ) : (a-b)^2 ≤ 2*a^2 + 2*b^2 := by
  linarith only [sq_nonneg (a+b)]

open Finset
variable {I : Type} [Fintype I]
theorem cycleBound (P : I → ℝ) (shift : Equiv.Perm I) :
    ∑ i, (P (shift i) - P i)^2 ≤ 4 * ∑ i, (P i)^2 := by
  have h := sum_le_sum (s := univ) fun i _ => differenceBound (P (shift i)) (P i)
  have eq : (∑ i, (P (shift i))^2) = ∑ i, (P i)^2 :=
    Equiv.sum_comp shift (fun i => (P i)^2)
  rw [sum_add_distrib,←mul_sum,←mul_sum,eq] at h
  linarith only [h]

theorem waveBound (a b c : I → ℝ) (P2 : ℝ)
    (ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, -1 ≤ b i ∧ b i ≤ 1)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (diff : ∑ i, ((a i-b i)^2+(b i-c i)^2+(c i-a i)^2) ≤ 4*P2) :
    -P2 - 2*∑ i, (a i*b i+b i*c i+c i*a i) ≤ (Fintype.card I : ℝ)/2 := by
  have h := sum_le_sum (s := univ) fun i _ => oneBox _ _ _ (ha i) (hb i) (hc i)
  simp only [sum_sub_distrib,←mul_sum,div_eq_mul_inv,←sum_mul,sum_const,card_univ,nsmul_eq_mul] at h
  linarith only [h,diff]

lemma waveGain (k : ℝ) :
    2*(k-2+2*(1/2)^2) - 6*(k-1)*(1/2)^2 = (k-3)/2 := by ring
#print axioms waveBound
#print axioms cycleBound
#print axioms waveGain
end
end Budget
