import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Socket
open Finset

variable {V : Type} [Fintype V]

-- Row prices cannot pay for every translated isolated vertex.
theorem obstruction [Nonempty V] (p : Equiv.Perm V) (f : V → V → ℝ)
    (skew : ∀ x y, f x y = -f y x) :
    ¬ ∀ x, 1 ≤ f x (p x) + f x (p.symm x) := by
  intro h
  have bound := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib] at bound
  have e := Equiv.sum_comp p (fun i => f i (p.symm i))
  simp only [p.symm_apply_apply] at e
  rw [← e, show (∑ i, f (p i) i) = -∑ i, f i (p i) from by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => skew _ _), add_neg_cancel] at bound
  exact (not_le_of_gt (sum_pos (fun i _ => one_pos) univ_nonempty)) bound

def sq (t : V → ℝ) := ∑ i, (t i)^2
def prod (t : V → ℝ) (p : Equiv.Perm V) := ∑ i, t i*t (p i)

theorem lap (p : Equiv.Perm V) (t : V → ℝ) : -2*sq t + 2*prod t p ≤ 0 := by
  have hs := sum_nonneg (s := univ) (fun i _ => sq_nonneg (t i-t (p i)))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at hs
  have e := Equiv.sum_comp p (fun i => (t i)^2)
  unfold sq prod
  linarith

theorem spectrum (p : Equiv.Perm V) (t : V → ℝ) :
    -3*sq t - 2*prod t p - 2*prod t (p.trans p) ≤ -(3/4)*sq t := by
  have point (x y z : ℝ) :
      0 ≤ 4*x^2 + y^2 + 4*z^2 + 4*(x*y) + 4*(y*z) + 8*(x*z) := by
    nlinarith [sq_nonneg (2*x + y + 2*z)]
  have h := sum_nonneg (s := univ) (fun i _ => point (t i) (t (p i)) (t (p (p i))))
  simp only [sum_add_distrib, ← mul_sum] at h
  have e := Equiv.sum_comp p (fun i => (t i)^2)
  have e' := Equiv.sum_comp p (fun i => (t (p i))^2)
  have g := Equiv.sum_comp p (fun i => t i * t (p i))
  unfold sq prod
  simp only [Equiv.trans_apply]
  linarith

theorem penalty (m s u r : ℝ) (hm : 0 < m) (hs : 0 ≤ s)
    (hu : u^2 ≤ 13*s) (hr : r ≤ 0 ∨ r ≤ u-m) :
    4*m*r ≤ 13*s := by
  rcases hr with h | h
  · nlinarith
  · nlinarith [sq_nonneg (u-2*m)]

theorem adaptive (m s q c extra : ℝ) (hm : 92 ≤ m) (hs : 0 ≤ s)
    (hq : q ≤ -(3/4)*s) (hc : c ≤ 0) (he : 4*m*extra ≤ 21*m*13*s) :
    (m-1/2)*q + c/2 + extra ≤ -3/8*s := by
  have hx : 4*extra ≤ 21*13*s := by
    by_contra! h
    nlinarith [mul_pos (show 0 < m by linarith) (sub_pos.mpr h)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hs,
    mul_le_mul_of_nonneg_left hq (show 0 ≤ m-1/2 by linarith)]

theorem gain (t m : ℝ) (ht : 0 < t) (hm : t ≤ m) :
    0 < 7*t*m^2 - (6*t*m^2 + t*(t-1)/2*m) := by
  have h : 0 < t*m*(2*m-t+1) :=
    mul_pos (mul_pos ht (by linarith)) (by linarith)
  linarith

#print axioms obstruction
#print axioms lap
#print axioms spectrum
#print axioms penalty
#print axioms adaptive
#print axioms gain
end Socket
