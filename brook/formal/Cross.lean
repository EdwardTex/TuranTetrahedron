import FiniteGain
noncomputable section
open Finset
namespace Tide.Center
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

def four (u v : V → ℝ) (F : V → V → V → V → ℝ) :=
 ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * u i * u j * v k * v l

lemma lastFour (u v : V → ℝ) (H : Kernel V) :
    four u v (fun i j k _ => H i j k) = tri H u u v * Tide.mass v := by
  unfold four tri Tide.mass
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_sum]

lemma exchangeFour (u v : V → ℝ) (F : V → V → V → V → ℝ) :
    four u v F = four v u (fun i j k l => F k l i j) := by
  unfold four
  have e (f : V → V → V → ℝ) :
      (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
    rw [sum_comm (f:=fun k i => ∑ j, f i j k)]
    exact sum_congr rfl fun i _ => sum_comm
  rw [e (fun i j k => ∑ l, F i j k l * u i * u j * v k * v l)]
  refine sum_congr rfl fun k _ => ?_
  rw [e]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma thirdFour (u v : V → ℝ) (H : Kernel V) :
    four u v (fun i j _ l => H i j l) = tri H u u v * Tide.mass v := by
  rw [← lastFour]
  unfold four
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

theorem crossMass {H : Kernel V} (h : Free H) (u v : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    2*tri H u u v * Tide.mass v + 2*tri H v v u * Tide.mass u ≤
      3*(Tide.mass u)^2*(Tide.mass v)^2 := by
  have he : four u v (fun _ _ _ _ => 1) = (Tide.mass u)^2*(Tide.mass v)^2 := by
    rw [lastFour]
    unfold tri Tide.mass
    simp only [one_mul,← mul_sum,← sum_mul]
    ring
  have e : four u v (fun i j k _ => H i j k) + four u v (fun i j _ l => H i j l) +
      four u v (fun i _ k l => H k l i) + four u v (fun _ j k l => H k l j) ≤
      3 * four u v (fun _ _ _ _ => 1) := by
    simp only [four,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    have p := h.noK i j k l
    rw [h.rotate i k l,h.rotate j k l] at p
    have b : H i j k+H i j l+H k l i+H k l j ≤ 3 := by
      rcases h.bit i j k with e0|e0 <;> rcases h.bit i j l with e1|e1 <;>
        rcases h.bit k l i with e2|e2 <;> rcases h.bit k l j with e3|e3 <;>
        norm_num [e0,e1,e2,e3] at p ⊢
    linarith only [mul_le_mul_of_nonneg_right b
      (mul_nonneg (mul_nonneg (mul_nonneg (hu i) (hu j)) (hv k)) (hv l))]
  rw [he,lastFour,thirdFour,exchangeFour u v, lastFour,exchangeFour u v,thirdFour] at e
  linarith only [e]
#print axioms crossMass
end Tide.Center
