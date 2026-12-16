import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LinkCounts
noncomputable section
open Finset
set_option maxHeartbeats 1600000
variable {X Y : Type} [Fintype X] [Fintype Y]
def E (w f : X → ℝ) := ∑ i, w i * f i
lemma mono (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {f g : X → ℝ}
    (h : ∀ i, f i ≤ g i) : E w f ≤ E w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
lemma const (w : X → ℝ) (c : ℝ) : E w (fun _ => c) = (∑ i, w i)*c := by
  rw [E, ← sum_mul]
lemma times (w f : X → ℝ) (c : ℝ) :
    E w (fun i => c * f i) = c * E w f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun i _ => by ring
lemma add (w f g : X → ℝ) :
    E w (fun i => f i + g i) = E w f + E w g := by
  simp only [E,mul_add,sum_add_distrib]
lemma sub (w f g : X → ℝ) :
    E w (fun i => f i - g i) = E w f - E w g := by
  simp only [E,mul_sub,sum_sub_distrib]
lemma swap (w : X → ℝ) (v : Y → ℝ) (f : X → Y → ℝ) :
    E w (fun i => E v (f i)) = E v (fun j => E w fun i => f i j) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma nn (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {f : X → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ E w f :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (h i)

/-- A common extension has mass f i, and its ordered nonedges have mass g i.
Only extensions of mass at least b have a density guarantee. -/
theorem duplicate (w f g : X → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (b δ : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ δ) (hg : ∀ i, 0 ≤ g i)
    (point : ∀ i, b ≤ f i → δ * (f i)^2 ≤ g i) :
    δ * (max (E w f - b) 0)^2 ≤ E w g := by
  rcases le_total (E w f) b with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simpa using nn w hw hg
  rw [max_eq_left (sub_nonneg.mpr h)]
  let t := E w f - b
  have ht : 0 ≤ t := sub_nonneg.mpr h
  have aux (i : X) : (2*δ*t)*f i - δ*(2*t*b+t^2) ≤ g i := by
    rcases le_total (f i) b with u|u
    · have a := mul_nonneg (mul_nonneg hd ht) (sub_nonneg.mpr u)
      linarith [hg i,mul_nonneg hd (sq_nonneg t)]
    · have a := mul_nonneg hd (sq_nonneg (f i-t))
      linarith [point i u, mul_nonneg (mul_nonneg hd ht)
        hb]
  have H := mono w hw aux
  rw [sub, times, const, sw] at H
  unfold t at H
  linarith

theorem cubeMean (w f : X → ℝ) (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hf : ∀ i, 0 ≤ f i) : (E w f)^3 ≤ E w (fun i => f i ^ 3) := by
  let m := E w f
  have hm : 0 ≤ m := nn w hw hf
  have h (i : X) : 3*m^2 * f i - 2*m^3 ≤ f i^3 := by
    linarith [mul_nonneg (sq_nonneg (f i-m))
      (add_nonneg (hf i) (show 0 ≤ 2*m by linarith))]
  have H := mono w hw h
  rw [sub, times, const, sw] at H
  unfold m at H
  linarith

lemma triple (w f : X → ℝ) :
    (E w fun i => E w fun j => E w fun k => f i*f j*f k) = (E w f)^3 := by
  simp only [E,pow_succ,pow_zero,one_mul,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The 3 by 3 complete bipartite density of a nonnegative kernel. -/
theorem grid (w : X → ℝ) (v : Y → ℝ) (J : X → Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hv : ∀ j, 0 ≤ v j) (sv : ∑ j, v j = 1) (hj : ∀ i j, 0 ≤ J i j) :
    (E w (fun i => E v (J i)))^9 ≤
     E w (fun i => E w (fun j => E w (fun k =>
        (E v fun t => J i t * J j t * J k t)^3))) := by
  let f (i j k : X) := E v fun t => J i t * J j t * J k t
  have hf (i j k : X) : 0 ≤ f i j k :=
    nn v hv fun t => mul_nonneg (mul_nonneg (hj i t) (hj j t)) (hj k t)
  have eq : (E w fun i => E w fun j => E w (f i j)) =
      E v (fun t => (E w fun i => J i t)^3) := by
    unfold f
    simp_rw [swap w v (fun k t => J _ t * J _ t * J k t)]
    simp_rw [swap w v (fun j t => E w fun k => J _ t * J j t * J k t)]
    rw [swap w v]
    exact sum_congr rfl fun t _ => congrArg (fun a => v t * a) (triple w (fun i => J i t))
  have h : (E w fun i => E v (J i))^3 ≤ E w (fun i => E w fun j => E w (f i j)) := by
    rw [eq, swap w v]
    exact cubeMean v _ hv sv fun t => nn w hw fun i => hj i t
  rw [show 9 = 3 * 3 from rfl, pow_mul]
  have n : 0 ≤ E w (fun i => E v (J i)) := nn w hw fun i => nn v hv (hj i)
  refine le_trans (pow_le_pow_left₀ (pow_nonneg n 3) h 3) ?_
  refine le_trans (cubeMean w _ hw sw (fun i => nn w hw fun j => nn w hw (hf i j))) ?_
  refine mono w hw fun i => le_trans (cubeMean w _ hw sw (fun j => nn w hw (hf i j))) ?_
  exact mono w hw fun j => cubeMean w _ hw sw (hf i j)

#print axioms duplicate
#print axioms grid
end
end LinkCounts
