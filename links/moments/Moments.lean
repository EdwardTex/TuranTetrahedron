import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Moments
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def avg (w : I → ℝ) (r : I → I → ℝ) :=
  ∑ y, ∑ x, w y * w x * r x y ^ 2

def quad (c : I → ℝ) (h : I → I → ℝ) (y z : I) :=
  ∑ x, c x * h x y * h x z

def linear (c : I → ℝ) (h : I → I → ℝ) (y : I) :=
  ∑ x, c x * h x y

def mix (w c : I → ℝ) (h k : I → I → ℝ) :=
  ∑ y, w y * ∑ x, c x * h x y * k x y

def coeff (w c : I → ℝ) (h k : I → I → ℝ) :=
  avg c h + 4 * mix w c h k + avg w k

theorem expansion (w c : I → ℝ) (h k : I → I → ℝ)
    (hs : ∀ x y, h x y = h y x) (ks : ∀ x y, k x y = k y x) (t : ℝ) :
    (avg (fun i => w i+t*c i) (fun x y => h x y+t*k x y) +
     avg (fun i => w i-t*c i) (fun x y => h x y-t*k x y))/2 =
     avg w h + t^2 * coeff w c h k + t^4 * avg c k := by
  have swap : mix w c h k = ∑ y, c y * ∑ x, w x * h x y * k x y := by
    unfold mix
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i, ks j i]
    ring
  have both : 4 * mix w c h k = 2 * mix w c h k +
      2 * ∑ y, c y * ∑ x, w x * h x y * k x y := by rw [← swap]; ring
  unfold coeff
  rw [both]
  unfold avg mix
  simp only [mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem sign (a b t : ℝ) (ht : 0 < t)
    (opt : ∀ s : ℝ, 0 < s → s ≤ t → s^2*a+s^4*b ≤ 0) : a ≤ 0 := by
  by_contra! ha
  let u := min t (min 1 (a/(1+|b|)))
  have hu : 0 < u := by unfold u; positivity
  have h := opt u hu (min_le_left _ _)
  have h1 : u ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : u ≤ a/(1+|b|) := le_trans (min_le_right _ _) (min_le_right _ _)
  have h3 := (le_div_iff₀ (by positivity : 0 < 1+|b|)).mp h2
  have h4 : u^2*|b| ≤ u*|b| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  have h5 : 0 < a+u^2*b := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs b) (sq_nonneg u)]
  nlinarith [mul_pos (sq_pos_of_pos hu) h5]

theorem vanish (w : I → ℝ) (k : I → I → ℝ) (hw : ∀ i, 0 < w i)
    (z : avg w k ≤ 0) : ∀ i j, k i j = 0 := by
  have h (j i : I) : 0 ≤ w j * w i * k i j ^ 2 :=
    mul_nonneg (mul_pos (hw j) (hw i)).le (sq_nonneg _)
  have r (j : I) : 0 ≤ ∑ i, w j * w i * k i j ^ 2 :=
    sum_nonneg fun i _ => h j i
  have e : avg w k = 0 := le_antisymm z (sum_nonneg fun j _ => r j)
  intro i j
  have a := (sum_eq_zero_iff_of_nonneg (fun j _ => r j)).mp e j (mem_univ _)
  have b := (sum_eq_zero_iff_of_nonneg (fun i _ => h j i)).mp a i (mem_univ _)
  by_contra ne
  exact (mul_pos (mul_pos (hw j) (hw i)) (sq_pos_of_ne_zero ne)).ne' b

theorem forward (w c : I → ℝ) (h k : I → I → ℝ) (hw : ∀ i, 0 < w i)
    (opt : coeff w c h k ≤ 0)
    (polar : ∀ g, (∀ z, linear g h z = 0) → ∀ y, linear g k y = 0)
    (mom : ∀ y z, quad c h y z = 0) : ∀ x y, k x y = 0 := by
  have hc : avg c h = 0 := by
    unfold avg
    refine sum_eq_zero fun y _ => ?_
    rw [← mul_zero (c y), ← mom y y]
    unfold quad
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hz : mix w c h k = 0 := by
    unfold mix
    refine sum_eq_zero fun y _ => ?_
    have e := polar (fun x => c x * h x y) (fun z => mom y z) y
    exact mul_eq_zero_of_right _ e
  unfold coeff at opt
  exact vanish w k hw (by linarith)

def gram (v : I → J → ℝ) (i j : I) := ∑ a, v i a * v j a
def tensor (c : I → ℝ) (v : I → J → ℝ) (a b : J) := ∑ i, c i * v i a * v i b

theorem interchange (r : I → I → J → J → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, r i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, r i j a b := by
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ b, r i j a b := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, r i j a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem normId (c : I → ℝ) (v : I → J → ℝ) :
    avg c (gram v) = avg (fun _ => 1) (tensor c v) := by
  unfold avg gram tensor
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [interchange]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem shift (c : I → ℝ) (p : ℝ) (h : I → I → ℝ)
    (hc : ∑ i, c i = 0) (hc' : ∀ i, linear c h i = 0) :
    avg c (fun i j => p-h i j) = avg c h := by
  unfold avg
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (∑ x, c y*c x*h x y^2) + (c y*p^2)*(∑ x, c x)
        - 2*c y*p*linear c h y := by
          unfold linear
          simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [hc, hc' y]; ring

theorem reverse (w c : I → ℝ) (p : ℝ) (h k : I → I → ℝ) (v : I → J → ℝ)
    (opt : coeff w c h k ≤ 0) (hc : ∑ i, c i = 0) (hc' : ∀ i, linear c h i = 0)
    (rep : ∀ i j, p-h i j = gram v i j)
    (hk : ∀ x y, k x y = 0) : ∀ a b, tensor c v a b = 0 := by
  have hh : avg c h ≤ 0 := by
    simpa [coeff, mix, avg, hk] using opt
  rw [← shift c p h hc hc', show (fun i j => p-h i j) = gram v from funext fun i =>
    funext fun j => rep i j, normId] at hh
  exact vanish _ _ (fun _ => by exact zero_lt_one) hh

theorem recover (c : I → ℝ) (p : ℝ) (h : I → I → ℝ) (v : I → J → ℝ)
    (hc : ∑ i, c i = 0) (hc' : ∀ i, linear c h i = 0)
    (rep : ∀ i j, p-h i j = gram v i j)
    (ht : ∀ a b, tensor c v a b = 0) : ∀ y z, quad c h y z = 0 := by
  intro y z
  have g : (∑ i, c i * gram v i y * gram v i z) =
      ∑ a, ∑ b, v y a * v z b * tensor c v a b := by
    unfold gram tensor
    simp only [mul_assoc, sum_mul_sum]
    simp only [mul_sum]
    calc
      _ = ∑ a, ∑ i, ∑ b, c i * (v i a * (v y a * (v i b * v z b))) := sum_comm
      _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
  calc
    _ = (∑ i, c i * gram v i y * gram v i z) + p * linear c h y +
         p * linear c h z - p^2 * (∑ i, c i) := by
      unfold quad linear
      simp only [← rep, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hc, hc', g, ht]

end
end Moments
#print axioms Moments.expansion
#print axioms Moments.sign
#print axioms Moments.forward
#print axioms Moments.reverse
#print axioms Moments.recover
