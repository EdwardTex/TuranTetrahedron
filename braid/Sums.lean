import Gram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]
def av (w : V → ℝ) (f : V → ℝ) := ∑ i, w i * f i
def triple (w : V → ℝ) (f : V → V → V → ℝ) :=
  av w fun i => av w fun j => av w fun k => f i j k
lemma av_add (w : V → ℝ) (f g : V → ℝ) :
    av w (fun i => f i + g i) = av w f + av w g := by
  simp [av,mul_add,Finset.sum_add_distrib]
lemma av_mul (w : V → ℝ) (a : ℝ) (f : V → ℝ) :
    av w (fun i => a*f i) = a*av w f := by
  simp [av, Finset.mul_sum,mul_left_comm]
lemma av_const (w : V → ℝ) (hw : ∑ i, w i = 1) (a : ℝ) :
    av w (fun _ => a) = a := by simp [av,← Finset.sum_mul,hw]
lemma av_le (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) {f g : V → ℝ} (h : ∀ i, f i ≤ g i) :
    av w f ≤ av w g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
lemma rotate (w : V → ℝ) (f : V → V → V → ℝ) :
    triple w (fun i j k => f j k i) = triple w f := by
  simp only [triple,av,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
lemma negative (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (f : V → V → V → ℝ)
    (h : ∀ i j k, f i j k + f j k i + f k i j ≤ 0) : triple w f ≤ 0 := by
  have h0 : triple w (fun i j k => f i j k + f j k i + f k i j) ≤
      triple w (fun _ _ _ => 0) :=
    av_le w hw fun i => av_le w hw fun j => av_le w hw fun k => h i j k
  have h1 := rotate w f
  have h2 := rotate w (fun i j k => f j k i)
  simp only [triple,av_add] at h0 h1 h2 ⊢
  have hz : av w (fun _ => (0:ℝ)) = 0 := by simp [av]
  simp only [hz] at h0
  linarith
lemma dot_nonneg (w : V → ℝ) (u : V → J) (i : J) :
    0 ≤ av w fun j => av w fun k => (dot i (u j) (u k) : ℝ) := by
  simp only [av,grams,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  conv_rhs =>
    arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro t _
  let v := fun j => w j * (F i (u j) t : ℝ)
  have aux : 0 ≤ (∑ j, v j) * (∑ j, v j) := mul_self_nonneg _
  rw [Finset.sum_mul] at aux
  simp only [Finset.mul_sum] at aux
  convert aux using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold v
  ring
end Braid
