import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Overlap
set_option maxHeartbeats 4000000

def quad (z g f c r s t : ℝ) : ℝ :=
  z*(72*z-32*g-16*f+76*c+32*r+50*s+32*t) +
  g*(-32*z+152*g+115*f+152*c-21*s) +
  f*(-16*z+115*g+116*f-43*c+21*r+21*t) +
  c*(76*z+152*g-43*f+152*c+37*s) +
  r*(32*z+21*f+64*r+43*s+64*t) +
  s*(50*z-21*g+37*c+43*r+75*s+43*t) +
  t*(32*z+21*f+64*r+43*s+64*t)

theorem row (z g f c r s t : ℝ)
    (hz : 0 ≤ z) (hg : 0 ≤ g) (hf : 0 ≤ f) (hs : 0 ≤ s)
    (maj : z+c+s ≤ g+f) (norm : z+g+f+c+r+s+t = 1) :
    128 + 39*c*(32*g-c) ≤ 4*quad z g f c r s t := by
  let h := g+f-(z+c+s)
  have hh : 0 ≤ h := sub_nonneg.mpr maj
  have hp : 0 ≤ h*(4*z+20*g+4*f+26*s) :=
    mul_nonneg hh (by linarith)
  have iden :
      4*quad z g f c r s t - 128*(z+g+f+c+r+s+t)^2 - 39*c*(32*g-c) =
      8*(h*(4*z+20*g+4*f+26*s)) + 192*h^2 +
      (32*(g-r-t)+11*f+32*c-11*s)^2/8 +
      (775*f-1088*c-71*s)^2/6200 +
      (6257*c-28256*s)^2/4849175 + 46396*s^2/6257 := by
    unfold quad
    dsimp [h]
    ring
  rw [norm, one_pow] at iden
  have H : 0 ≤ 4*quad z g f c r s t - 128*1 - 39*c*(32*g-c) := by
    rw [iden]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) hp) (mul_nonneg (by norm_num) (sq_nonneg _)))
      (div_nonneg (sq_nonneg _) (by norm_num)))
      (div_nonneg (sq_nonneg _) (by norm_num)))
      (div_nonneg (sq_nonneg _) (by norm_num)))
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
  linarith only [H]

open Finset
theorem bound {V : Type} [Fintype V] (w z g f c r s t : V → ℝ) (p : ℝ)
    (pos : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, 0 ≤ f i)
    (hs : ∀ i, 0 ≤ s i) (maj : ∀ i, z i+c i+s i ≤ g i+f i)
    (norm : ∀ i, z i+g i+f i+c i+r i+s i+t i = 1)
    (price : ∑ i, w i * quad (z i) (g i) (f i) (c i) (r i) (s i) (t i) ≤ 72*(1-p)) :
    p + 13/96 * (∑ i, w i * (c i*(32*g i-c i))) ≤ 5/9 := by
  have H := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (row _ _ _ _ _ _ _ (hz i) (hg i) (hf i) (hs i) (maj i) (norm i)) (pos i))
  simp only [mul_add, sum_add_distrib] at H
  simp_rw [show ∀ i, w i * (39*c i*(32*g i-c i)) = 39*(w i*(c i*(32*g i-c i)))
      from fun _ => by ring,
    show ∀ i, w i * (4*quad (z i) (g i) (f i) (c i) (r i) (s i) (t i)) =
      4*(w i*quad (z i) (g i) (f i) (c i) (r i) (s i) (t i)) from fun _ => by ring] at H
  rw [← sum_mul, one, ← mul_sum, ← mul_sum] at H
  linarith only [H,price]

#print axioms row
#print axioms bound
end Overlap
