import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Dense
-- Complementary pairs in the order 01,02,03,12,13,23.
def wedges (a b c : Nat) := a*b+a*c+b*c
def count (a b c d e f : Nat) :=
  let n := a+b+c+d+e+f
  let k := if n = 0 then 24 else if n = 1 then 4 else 0
  let y := wedges a b c + wedges a d e + wedges b d f + wedges c e f
  let r := a*(b*e+c*d)+b*(a*f+c*d)+c*(a*f+b*e)+
    d*(a*f+e*b)+e*(a*f+d*c)+f*(b*e+d*c)
  24 + 12*y ≤ k+20*n+4*r
instance (a b c d e f : Nat) : Decidable (count a b c d e f) := by
  unfold count
  infer_instance
set_option maxHeartbeats 1600000
theorem four : ∀ a b c d e f : Fin 2, count a b c d e f := by decide +kernel
theorem gap {q p y r K : ℝ} (root : p*p = q)
    (cost : 1-5*q+6*y-2*r ≤ K) (cs : r ≤ p*y) (sub : r ≤ q*q)
    (hy : 0 ≤ y) :
    2*q+min 0 (q*p*(3-10*p)) ≤ 27*(q-y)-5*(1-K) := by
  have e : 3*y-10*r ≥ min 0 (q*p*(3-10*p)) := by
    rcases le_total (10*p) 3 with h|h
    · linarith only [cs,mul_le_mul_of_nonneg_right h hy,min_le_left (0:ℝ) (q*p*(3-10*p))]
    rcases le_total y (q*p) with u|u
    · linarith only [cs,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h),
        congrArg (fun x => q*x) root,min_le_right (0:ℝ) (q*p*(3-10*p))]
    linarith only [sub,u,congrArg (fun x => q*x) root,min_le_right (0:ℝ) (q*p*(3-10*p))]
  linarith only [e,cost]

theorem interval {q p y r K A U rho : ℝ} (hp : 0 ≤ p) (root : p*p = q)
    (cost : 1-5*q+6*y-2*r ≤ K) (cs : r ≤ p*y) (sub : r ≤ q*q)
    (hy : 0 ≤ y) (lo : 1/100 ≤ q) (hi : q ≤ 3/8)
    (price : A-U ≤ rho-3*(q-y)) (bound : rho ≤ 55746/100000) :
    A-U+143/450000 ≤ 5*K/9 := by
  have n : 0 ≤ q := by linarith
  have g := gap root cost cs sub hy
  have step : (1:ℝ)/50 ≤ 2*q+min 0 (q*p*(3-10*p)) := by
    rw [← sub_le_iff_le_add']
    apply le_min
    · linarith only [lo]
    rcases le_total (10*p) 3 with h|h
    · linarith only [lo,mul_nonneg (mul_nonneg n hp) (sub_nonneg.mpr h)]
    rcases le_total p (1/2) with a|a
    · have b : 1 ≤ 2+3*p-10*p*p := by
        linarith only [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 10*p+2 by linarith)]
      have u : 9/100 ≤ q := by nlinarith only [root,h]
      linarith only [u,mul_le_mul_of_nonneg_left b n]
    have v : p ≤ 613/1000 := by nlinarith only [hi,root]
    have b : 2/25 ≤ 2+3*p-10*p*p := by
      linarith only [mul_nonneg (sub_nonneg.mpr v) (show 0 ≤ 10*p+313/100 by linarith)]
    have u : 1/4 ≤ q := by nlinarith only [root,a]
    linarith only [u,mul_le_mul_of_nonneg_left b n]
  linarith only [price,bound,g,step]
#print axioms four
#print axioms gap
#print axioms interval
end Dense
