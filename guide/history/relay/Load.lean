import Relay
namespace Load
open Finset
variable {X Z : Type} [Fintype X] [Fintype Z]
set_option maxHeartbeats 2000000
noncomputable def miss (w : Z → ℝ) (F : X → Z → Z → Prop)
    (U : Z → Z → Prop) (i : X) : ℝ := by
  classical
  exact ∑ k, ∑ l, if U k l ∧ ¬ F i k l then w k * w l else 0
noncomputable def need (w : Z → ℝ) (S : X → X → Z → Prop)
    (U : Z → Z → Prop) (i j : X) : ℝ := by
  classical
  exact ∑ k, ∑ l, if U k l ∧ S i j k ∧ S i j l then w k * w l else 0

omit [Fintype X] in
lemma unionCover (w : Z → ℝ) (F : X → Z → Z → Prop) (S : X → X → Z → Prop)
    (U : Z → Z → Prop) (hw : ∀ k, 0 ≤ w k)
    (free : ∀ i j k l, S i j k → S i j l → F i k l → F j k l → False)
    (i j : X) : need w S U i j ≤ miss w F U i + miss w F U j := by
  classical
  unfold need miss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro l _
  have h := mul_nonneg (hw k) (hw l)
  by_cases hn : U k l ∧ S i j k ∧ S i j l
  · rw [if_pos hn]
    by_cases hf : F i k l
    · have hj : U k l ∧ ¬ F j k l := ⟨hn.1,free i j k l hn.2.1 hn.2.2 hf⟩
      rw [if_pos hj]
      split <;> linarith only [h]
    · have hi : U k l ∧ ¬ F i k l := ⟨hn.1,hf⟩
      rw [if_pos hi]
      split <;> linarith only [h]
  · rw [if_neg hn]
    split_ifs <;> linarith only [h]
lemma allocation (v p : X → ℝ) (q c : X → X → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ i j, q i j = q j i)
    (row : ∀ i, ∑ j, v j * q i j ≤ 1)
    (cost : ∀ i j, 2*c i j ≤ q i j*(p i+p j)) :
    (∑ i, ∑ j, v i*v j*c i j) ≤ ∑ i, v i*p i := by
  have one : (∑ i, ∑ j, v i*p i*(v j*q i j)) ≤ ∑ i, v i*p i := by
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (hv i) (hp i)) (row i)
  have two : (∑ i, ∑ j, v j*p j*(v i*q j i)) ≤ ∑ i, v i*p i := by
    rw [sum_comm]
    exact one
  have both := add_le_add one two
  rw [← sum_add_distrib] at both
  have bnd : (∑ i, ∑ j, v i*v j*c i j) + (∑ i, ∑ j, v i*v j*c i j)
      ≤ (∑ i, v i*p i) + (∑ i, v i*p i) := by
    apply le_trans _ both
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [hs j i]
    linarith only [mul_le_mul_of_nonneg_left (cost i j) (mul_nonneg (hv i) (hv j))]
  linarith only [bnd]

theorem charge (v : X → ℝ) (w : Z → ℝ) (F : X → Z → Z → Prop)
    (S : X → X → Z → Prop) (U : Z → Z → Prop) (q c : X → X → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (free : ∀ i j k l, S i j k → S i j l → F i k l → F j k l → False)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i j, q i j = q j i)
    (row : ∀ i, ∑ j, v j * q i j ≤ 1)
    (cost : ∀ i j, 2*c i j ≤ q i j*need w S U i j) :
    (∑ i, ∑ j, v i*v j*c i j) ≤ ∑ i, v i*miss w F U i := by
  refine allocation v (miss w F U) q c hv ?_ hs row ?_
  · intro i
    unfold miss
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro l _
    split
    · exact mul_nonneg (hw k) (hw l)
    · exact le_rfl
  · intro i j
    exact (cost i j).trans (mul_le_mul_of_nonneg_left
      (unionCover w F S U hw free i j) (hq i j))
#print axioms unionCover
#print axioms allocation
#print axioms charge
end Load
