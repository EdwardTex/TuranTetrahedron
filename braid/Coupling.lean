import Layers
import Sample
noncomputable section
namespace Braid.Layers
/-- Each summand uses only one of the three observed pairs. -/
theorem pairSums {n : ℕ} (F G H : Fin n → Fin n → ℝ) :
    (∑ a, ∑ b, (F a b + G a (complete a b) + H b (complete a b))) =
      ∑ a, ∑ b, (F a b + G a b + H a b) := by
  have aux (K : Fin n → Fin n → ℝ) :
      (∑ a, ∑ b, K a (complete a b)) = ∑ a, ∑ b, K a b := by
    apply Finset.sum_congr rfl
    intro a _
    exact Equiv.sum_comp (partner a) (K a)
  have rev : (∑ a, ∑ b, H b (complete a b)) = ∑ a, ∑ b, H a b := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; rw [swap b a]
    exact aux H
  simp only [Finset.sum_add_distrib,aux G,rev]

/-- Exchangeable two-layer coupling. qk is the probability of exactly k
late representatives. First two factorial moments fix the marginals. -/
def valid (t q0 q1 q2 q3 : ℝ) :=
  0 ≤ q0 ∧ 0 ≤ q1 ∧ 0 ≤ q2 ∧ 0 ≤ q3 ∧ q0+q1+q2+q3=1 ∧
    q1+2*q2+3*q3=3*t ∧ q2+3*q3=3*t^2

theorem lower (t q0 q1 q2 q3 : ℝ) (h : valid t q0 q1 q2 q3) :
    3*(1-t)*max (2*t-1) 0 ≤ q2 := by
  unfold valid at h
  rcases h with ⟨h0,_,h2,_,ha,hb,hc⟩
  rcases le_total (2*t-1) 0 with u|u
  · rw [max_eq_right u]; linarith
  · rw [max_eq_left u]; linarith

theorem attainable (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let d := 3*(1-t)*max (2*t-1) 0
    valid t ((1-t)*(1-2*t)+d/3) (3*t*(1-t)-d) d (t^2-d/3) := by
  dsimp only
  unfold valid
  rcases le_total (2*t-1) 0 with u|u
  · rw [max_eq_right u]
    have h0 := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1-2*t by linarith)
    have h1 := mul_nonneg ht (sub_nonneg.mpr hu)
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [sq_nonneg t]
  · rw [max_eq_left u]
    have h2 := mul_nonneg (sub_nonneg.mpr hu) u
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [sq_nonneg (1-t),sq_nonneg (t-1/2)]

theorem twoLayerCharge (x : ℝ) (hl : 11/20 ≤ x) (hu : x ≤ 1) :
    0 ≤ (1-x) * (x^2/3-4/27*(x-11/9*(1-x))^2) := by
  apply mul_nonneg (by linarith)
  have h := pow_le_pow_left₀ (show 0 ≤ x-11/9*(1-x) by linarith)
    (show x-11/9*(1-x) ≤ x by linarith) 2
  linarith [sq_nonneg x]
#print axioms pairSums
#print axioms lower
#print axioms attainable
#print axioms twoLayerCharge
end Braid.Layers
