import Prism
namespace Prism
open Finset Rank
set_option maxHeartbeats 2400000
noncomputable section

-- A >= B are the two first moments of the truncated deficits.
-- 'move' is the necessary one-sided inequality at a maximum.
theorem peak {L A B V D : ℝ} (hl : 0 < L) (hb : 0 ≤ B) (hab : B ≤ A)
    (move : L*V ≤ L^2*A - A*(A-B))
    (cover : L^3/3 ≤ V+2*D) :
    13*L*(L^2-2*(A+B)) ≤ 96*D := by
  have h : 16*(L*V) ≤ 8*L^2*(A+B)+L^4 := by
    linarith only [move,sq_nonneg (L^2-4*(A-B)), mul_nonneg hb (sub_nonneg.mpr hab)]
  have k : 16*V ≤ 8*L*(A+B)+L^3 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [h]
  linarith only [k,cover,mul_nonneg hl.le (add_nonneg (hb.trans hab) hb)]

lemma cap {L H D c : ℝ} (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hp : 13*L*(L^2-2*H) ≤ 96*D) (he : 96*D ≤ 13*c^3) :
    L^2-2*H ≤ c^2 := by
  rcases le_total L c with h|h
  · linarith [pow_le_pow_left₀ hl h 2]
  by_contra! hh'
  have k := mul_lt_mul_of_pos_left hh' (by
    by_contra! hn
    have e : L = 0 := le_antisymm hn hl
    rw [e] at hh'
    nlinarith [sq_nonneg c] : 0 < L)
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg c)]

lemma fee {s t L r b c : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ r)
    (h1 : s^2+t^2 ≤ b) (h2 : (max (s+t-L) 0)^2 ≤ b+c^2) :
    2*r*(s+t-L) ≤ r^2+b+c*min r c := by
  rcases le_total r c with h|h
  · rw [min_eq_left h]
    linarith only [h1,sq_nonneg (s-r),sq_nonneg (t-r),
      mul_le_mul_of_nonneg_left h hr,mul_nonneg hr hl]
  rw [min_eq_right h]
  linarith only [h2,sq_nonneg (r-max (s+t-L) 0),
    mul_le_mul_of_nonneg_left (le_max_left (s+t-L) (0:ℝ)) hr]

-- A single cover of the alternating squares is paid for once per board.
theorem oneCover {E : Type} (S : Finset E) (w r : E → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hr : ∀ i ∈ S,0 ≤ r i) :
    (∑ i ∈ S,w i*(c*min (r i) c)) ≤ bil S S w r w r /2 + c^3/2 := by
  have k := young ({()} : Finset Unit) S (fun _ => c/2) (fun _ => c) w r
    (fun _ _ => hc) hr
  simp only [bil,sum_singleton] at k
  rw [min_self] at k
  have eq : (∑ i ∈ S,w i*(c*min (r i) c)) =
      2*(∑ i ∈ S,c/2*w i*min c (r i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [min_comm]; ring
  rw [eq]
  unfold bil
  linarith only [k]
#print axioms peak
#print axioms cap
#print axioms fee
#print axioms oneCover
end
end Prism

namespace Rank.Board
open Finset
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] [DecidableEq V] (G : Board V)
theorem cyclic (m : V → V → ℝ) (b : V → ℝ) (c hMono slack D : ℝ)
    (hc : 0 ≤ c) (he : c^3 ≤ 6*D)
    (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i j, 0 < G.p i j →
      2*G.scale i j*m i j ≤ (G.scale i j)^2+b i+b j+c*min (G.scale i j) c)
    (cover : hMono + G.cost G.scale/2 + G.energy/4 + slack ≤ rect G.p univ univ) :
    hMono + G.cost m + slack + D/2 ≤ rect G.p univ univ + G.load b + 2*D := by
  let f := fun i j => c*min (G.scale i j) c/(2*G.scale i j)
  have pay := G.invoice (fun i j => m i j - f i j) b hb (by
    intro i j h
    have ti : 0 < G.t i := by
      have st : G.p i j ≤ ∑ k,G.p i k :=
        single_le_sum (f:=G.p i) (fun k _ => G.pn i k) (mem_univ _)
      rw [G.row] at st
      by_contra! nt
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (G.wn i) nt)) (h.trans_le st)
    have s : 0 < G.scale i j := ti.trans_le (le_max_left _ _)
    dsimp [f]
    rw [mul_sub,mul_div_cancel₀ _ (by linarith : 2*G.scale i j ≠ 0)]
    linarith only [hm i j h])
  have k := Prism.oneCover univ G.prices G.heights hc (fun i _ => (G.tn i.1).trans (le_max_left _ _))
  rw [Fintype.sum_prod_type] at k
  have eq : 2*G.cost f = ∑ i,∑ j,G.q i j*(c*min (G.scale i j) c) := by
    unfold cost
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [q,f,scale,div_eq_mul_inv,mul_inv_rev]
    ring
  have ke : 2*G.cost f ≤ G.energy/2 + c^3/2 := by rw [eq]; exact k
  have eq' : G.cost (fun i j => m i j - f i j) = G.cost m - G.cost f := by
    simp only [cost,mul_sub,sum_sub_distrib]
  linarith only [pay,eq',cover,ke,he]
#print axioms cyclic
end
end Rank.Board
