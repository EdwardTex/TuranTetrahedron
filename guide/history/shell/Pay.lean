import Energy
namespace Rank.Board
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] (G : Board V)

def load (b : V → ℝ) := ∑ i,G.w i*b i
def cost (m : V → V → ℝ) := ∑ i, ∑ j,G.p i j*m i j
def scale (i j : V) := max (G.t i) (G.t j)

lemma row_bound (i : V) : (∑ j, G.q i j) ≤ G.w i := by
  rcases (G.tn i).eq_or_lt with h|h
  · have zero (j : V) : G.p i j = 0 := by
      have m : G.p i j ≤ ∑ k,G.p i k := single_le_sum (f:=G.p i) (fun k _ => G.pn i k) (mem_univ _)
      rw [G.row,←h,mul_zero] at m
      exact m.antisymm (G.pn i j)
    simpa [q,zero] using G.wn i
  have m : (∑ j, G.q i j) ≤ ∑ j, G.p i j/G.t i :=
    sum_le_sum fun j _ => div_le_div_of_nonneg_left (G.pn i j) h (le_max_left _ _)
  apply le_trans m
  simp only [div_eq_mul_inv,←sum_mul,G.row]
  rw [mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

lemma symq (i j : V) : G.q i j = G.q j i := by unfold q; rw [G.sym i j,max_comm]

lemma pools (m : V → V → ℝ) (b : V → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j, 0 < G.p i j → m i j ^ 2 ≤ b i+b j) :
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
    nlinarith [mul_nonneg e.le (sq_nonneg (G.scale i j-m i j))]
  linarith

theorem compensate (m u : V → V → ℝ) (b o : V → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i j, 0 < G.p i j → m i j ^ 2 ≤ b i+b j)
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
  linarith [G.pools m b hb hm]
#print axioms compensate
end
end Rank.Board
