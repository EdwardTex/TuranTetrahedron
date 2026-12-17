import Order
import Pay
namespace Prism
open Finset Rank
set_option maxHeartbeats 2400000
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def Ledger (a b l d : ℝ) : ℝ :=
  a+b-l+((min l (min a b))^2+(d-max (a+b-l) 0)^2)/(2*d)
lemma localLedger {a b l d p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hd : 0 < d) (hp : a^2+b^2 ≤ p)
    (hq : max (a-l) 0 * max (b-l) 0 ≤ q) :
    2*d*Ledger a b l d ≤ d^2+p+2*q := by
  have h := splitCharge ha hb hl hp hq
  unfold Ledger
  rw [mul_add,mul_div_cancel₀ _ (by linarith : 2*d ≠ 0)]
  linarith only [h,mul_le_mul_of_nonneg_left (le_max_left (a+b-l) (0:ℝ)) hd.le]
-- A witness relation is a set of ordered pairs (u,v) against the marked pair ij.
-- Both endpoints can charge the same two positions, but never need to do so.
theorem witnesses {U : Type} [Fintype U] (w : U → ℝ) (hw : ∀ i, 0 ≤ w i)
    (wit costX costY xFace yFace : U → U → Bool)
    (safe : ∀ i j, wit i j → xFace i j → yFace i j → False)
    (xmiss : ∀ i j, wit i j → ¬ xFace i j → costX i j)
    (ymiss : ∀ i j, wit i j → ¬ yFace i j → costY i j) :
    (∑ i, ∑ j, if wit i j then w i*w j else 0) ≤
    (∑ i, ∑ j, if costX i j then w i*w j else 0) +
    (∑ i, ∑ j, if costY i j then w i*w j else 0) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hw' := mul_nonneg (hw i) (hw j)
  by_cases h : wit i j
  · rw [if_pos h]
    by_cases f : xFace i j
    · rw [if_pos (ymiss i j h (safe i j h f))]
      split <;> linarith
    · rw [if_pos (xmiss i j h f)]
      split <;> linarith
  · rw [if_neg h]; split_ifs <;> linarith
#print axioms localLedger
#print axioms witnesses
end
end Prism
namespace Rank.Board
open Finset
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V] (G : Board V)
lemma invoice (m : V → V → ℝ) (b : V → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j, 0 < G.p i j → 2*G.scale i j*m i j ≤ (G.scale i j)^2+b i+b j) :
    G.cost m ≤ G.cost G.scale/2 + G.load b := by
  have row : (∑ i, ∑ j, G.q i j*b i) ≤ G.load b := by
    apply sum_le_sum
    intro i _
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (G.row_bound i) (hb i)
  have eq : (∑ i, ∑ j, G.q i j*b j) = ∑ i, ∑ j, G.q i j*b i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.symq i j]
  have pair : 2*G.cost m ≤ G.cost G.scale +
      (∑ i, ∑ j, G.q i j*b i) + ∑ i, ∑ j, G.q i j*b j := by
    unfold cost
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    rcases (G.pn i j).eq_or_lt with e|e
    · simp [q,← e]
    have ti : 0 < G.t i := by
      have m' : G.p i j ≤ ∑ k,G.p i k :=
        single_le_sum (f:=G.p i) (fun k _ => G.pn i k) (mem_univ _)
      rw [G.row] at m'
      by_contra! nt
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (G.wn i) nt)) (e.trans_le m')
    have s : 0 < G.scale i j := ti.trans_le (le_max_left _ _)
    have t := h i j e
    have d := mul_le_mul_of_nonneg_left t e.le
    change 2*(G.p i j*m i j) ≤ G.p i j * G.scale i j +
      G.p i j / G.scale i j * b i + G.p i j / G.scale i j * b j
    field_simp
    rw [le_div_iff₀ s]
    linarith only [d]
  linarith

theorem book (m u : V → V → ℝ) (b o : V → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i j, 0 < G.p i j → 2*G.scale i j*m i j ≤ (G.scale i j)^2+b i+b j)
    (hu : ∀ i j, 0 < G.p i j → max (o i) (o j) ≤ u i j)
    (hMono slack : ℝ)
    (cover : hMono + G.cost G.scale/2 + G.energy/4 + slack ≤ rect G.p univ univ) :
    hMono + G.cost m + slack ≤ G.cost u + G.load b + G.load (fun i => (o i-1)^2) := by
  let v := fun i => max (1-o i) 0
  have hv : ∀ i, 0 ≤ v i := fun _ => le_max_right _ _
  have ch := G.charge v hv
  have loss : rect G.p univ univ ≤ G.cost u + G.cost (fun i j => min (v i) (v j)) := by
    unfold cost rect
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rcases (G.pn i j).eq_or_lt with e|e
    · simp [← e]
    have k := hu i j e
    have m' : 1-u i j ≤ min (v i) (v j) := le_min
      (le_trans (sub_le_sub_left ((le_max_left _ _).trans k) _) (le_max_left _ _))
      (le_trans (sub_le_sub_left ((le_max_right _ _).trans k) _) (le_max_left _ _))
    dsimp
    linarith [mul_le_mul_of_nonneg_left m' e.le]
  have vv : G.load (fun i => (v i)^2) ≤ G.load (fun i => (o i-1)^2) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (G.wn i)
    dsimp [v]
    rcases le_total (1-o i) 0 with e|e
    · rw [max_eq_right e];nlinarith [sq_nonneg (o i-1)]
    · rw [max_eq_left e];exact le_of_eq (by ring)
  change G.cost (fun i j => min (v i) (v j)) ≤ G.load (fun i => v i^2) + G.energy/4 at ch
  linarith [G.invoice m b hb hm]
#print axioms book
end
end Rank.Board
