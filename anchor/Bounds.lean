import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Blocks
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {X Y : Type} [Fintype X] [Fintype Y]
def E (w f : X → ℝ) := ∑ x, w x * f x
lemma const (w : X → ℝ) (hw : ∑ x, w x = 1) (a : ℝ) :
    E w (fun _ => a) = a := by rw [E, ← sum_mul, hw, one_mul]
lemma add (w f g : X → ℝ) :
    E w (fun i => f i + g i) = E w f + E w g := by
  simp only [E,mul_add,sum_add_distrib]
lemma mono (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {f g : X → ℝ}
    (h : ∀ i, f i ≤ g i) : E w f ≤ E w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
lemma swap (w : X → ℝ) (z : Y → ℝ) (f : X → Y → ℝ) :
    E w (fun x => E z (f x)) = E z (fun y => E w fun x => f x y) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma jensen (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (f : X → ℝ) :
    (E w f)^2 ≤ E w (fun i => (f i)^2) := by
  have h : E w (fun i => 0) ≤ E w (fun i => (f i)^2 + (-2*E w f)*f i + (E w f)^2) :=
    mono w hw fun i => by linarith [sq_nonneg (f i - E w f)]
  have factor (a : ℝ) : E w (fun i => a*f i) = a * E w f := by
    simp only [E,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [add, add, const w hs 0, const w hs ((E w f)^2), factor] at h
  linarith
lemma squareProduct (w f : X → ℝ) :
    E w (fun x => E w (fun y => f x*f y)) = (E w f)^2 := by
  simp only [E,sq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def cross (u : X → ℝ) (v : Y → ℝ) (h : X → X → Y → ℝ) :=
  E u fun x => E u fun y => E v (h x y)

lemma lower (u : X → ℝ) (hu : ∀ i, 0 ≤ u i) (su : ∑ i, u i = 1)
    (v : Y → ℝ) (h : X → X → Y → ℝ) :
    cross u v h ^ 2 ≤ E u (fun x => E u (fun y =>
      E v (fun z => E v (fun t => h x y z*h x y t)))) := by
  unfold cross
  refine le_trans (jensen u hu su _) (mono u hu fun x => ?_)
  refine le_trans (jensen u hu su _) (mono u hu fun y => ?_)
  exact le_of_eq (squareProduct v (h x y)).symm

/-- Four-position exclusion is used directly, including repeated samples. -/
theorem twoSides (u : X → ℝ) (hu : ∀ i, 0 ≤ u i) (su : ∑ i, u i = 1)
    (v : Y → ℝ) (hv : ∀ i, 0 ≤ v i) (sv : ∑ i, v i = 1)
    (h : X → X → Y → ℝ) (g : Y → Y → X → ℝ)
    (free : ∀ x y z t, h x y z*h x y t + g z t x*g z t y ≤ 1) :
    cross u v h ^ 2 + cross v u g ^ 2 ≤ 1 := by
  have H : E u (fun x => E u fun y => E v fun z => E v fun t =>
      h x y z*h x y t + g z t x*g z t y) ≤
      E u (fun _ => E u fun _ => E v fun _ => E v fun _ => 1) :=
    mono u hu fun x => mono u hu fun y => mono v hv fun z => mono v hv fun t => free x y z t
  simp only [add, const u su, const v sv] at H
  have flip (F : X → X → Y → Y → ℝ) :
      E u (fun x => E u fun y => E v fun z => E v fun t => F x y z t) =
      E v (fun z => E v fun t => E u fun x => E u fun y => F x y z t) := by
    simp_rw [swap u v (fun y z => E v fun t => F _ y z t)]
    rw [swap u v]
    simp_rw [swap u v (fun y t => F _ y _ t)]
    simp_rw [swap u v (fun x t => E u fun y => F x y _ t)]
  rw [flip (fun x y z t => g z t x*g z t y)] at H
  exact le_trans (add_le_add (lower u hu su v h) (lower v hv sv u g)) H
end
end Blocks

namespace Blocks
open Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem young (x y q r t : ℝ) (h : q^2+r^2 ≤ 1) :
    2*t*(x*q+y*r) ≤ x^2+y^2+t^2 := by
  nlinarith only [sq_nonneg (x-t*q), sq_nonneg (y-t*r),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]

/-- V denotes the weighted sum of s_i²+s_j² over ordered distinct pairs.
    The price hypothesis follows by summing young, with mixed density P. -/
theorem prices (P c V : ℝ) (hc1 : c ≤ 1)
    (hv : V ≤ c/2) (hw : V ≤ c*(1-c))
    (price : ∀ t : ℝ, 4*t*P ≤ 3*(V+t^2*(1-c))) :
    P ≤ 8/15 ∧ P ≤ 9/10-7*c/10 ∧ P ≤ 3/2*(1-c) := by
  refine ⟨?_,?_,?_⟩
  · linarith only [price (45/64), hv, hc1]
  · nlinarith only [price (3/4),hw,sq_nonneg (c-91/160)]
  · nlinarith only [price 1,hw,sq_nonneg (1-c)]

/-- Check only four rational knots for the upper envelope. -/
theorem reduce (c P F G d A : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hd : 0 ≤ d)
    (price : P ≤ 8/15 ∧ P ≤ 9/10-7*c/10 ∧ P ≤ 3/2*(1-c))
    (l : F + d*(8/15) ≤ A)
    (m : (1-11/21)*F + (11/21)*G + d*(8/15) ≤ A)
    (n : (1-3/4)*F + (3/4)*G + d*(3/8) ≤ A)
    (r : G ≤ A) :
    (1-c)*F + c*G + d*P ≤ A := by
  rcases price with ⟨h1,h2,h3⟩
  by_cases u : c ≤ 11/21
  · have hp := mul_le_mul_of_nonneg_left h1 hd
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l),
      mul_nonneg hc (sub_nonneg.mpr m)]
  by_cases v : c ≤ 3/4
  · have hp := mul_le_mul_of_nonneg_left h2 hd
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr m),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge u)) (sub_nonneg.mpr n)]
  · have hp := mul_le_mul_of_nonneg_left h3 hd
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr n),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge v)) (sub_nonneg.mpr r)]

theorem gameLower (k : ℝ) (hk : 17 ≤ k) :
    5/9 + 4/(9*k) ≤ (5/8)*((k-1)/k) := by
  have h : 0 < k := by linarith
  apply le_of_mul_le_mul_right _ h
  rw [add_mul, show 4/(9*k)*k = (4:ℝ)/9 by rw [← div_div,div_mul_cancel₀ _ h.ne'],
    mul_assoc,div_mul_cancel₀ _ h.ne']
  linarith

#print axioms twoSides
#print axioms young
#print axioms prices
#print axioms reduce
#print axioms gameLower
end
end Blocks

namespace Blocks
theorem gameUpper (x y z t : ℝ) (s : x+y+z=1) (ht : t ≤ 1) :
    (1-t)*(2/3-(x^2+y^2+z^2)/3) + t ≤ 5/9+4*t/9 := by
  have h : 2/3-(x^2+y^2+z^2)/3 ≤ 5/9 := by
    nlinarith only [congrArg (fun v : ℝ => v^2) s,
      sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht)]

/-- Replacing a set by m fresh clones of a single anchor. The polynomial
on the left is the change allowed by a fixed support budget. -/
theorem replace (b M D J h L : ℝ) (hb : 0 < b)
    (opt : 3*b^2*(M-2*D)+b^3*(3*J-h)+b^3*L ≤ 0) :
    M + b*J + b/3*(L-h) ≤ 2*D := by
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 3 by norm_num) (pow_pos hb 2))
  linarith only [opt]

/-- Apply conditional negative definiteness to normalized restrictions of
the blocks and average, then combine with the replacement test. -/
theorem force (b lm h M C t : ℝ) (hb : 0 < b) (ht : t < 1)
    (localBound : b*lm ≤ 3*M-2*b*h)
    (between : M ≤ t*M+b*C) :
    (1-t)*(lm+2*h) ≤ 3*C := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left localBound (sub_nonneg.mpr ht.le), between]
#print axioms gameUpper
#print axioms replace
#print axioms force
end Blocks

namespace Blocks
/-- H counts monochromatic triples, P counts those using two blocks,
R counts those using three, and E is the external contribution. -/
theorem spread (H P R E t L : ℝ)
    (input : (1-t)*(L+2*(H+P+R)) ≤ 3*(2*P/3+R+E)) :
    (1-t)*(L+2*H) ≤ 2*t*P+(1+2*t)*R+3*E := by
  linarith only [input]

theorem thirds (c P V : ℝ) (hc : c ≤ 1/3) (hv : V ≤ (4/9)*c)
    (price : ∀ u : ℝ, 4*u*P ≤ 3*(V+u^2*(1-c))) :
    P ≤ 577/1224 ∧ P < 17/36 := by
  constructor <;> linarith only [hc,hv,price (17/36)]

theorem quarters (c P V : ℝ) (hc : c ≤ 1/4) (hv : V ≤ (3/8)*c)
    (price : ∀ u : ℝ, 4*u*P ≤ 3*(V+u^2*(1-c))) :
    P ≤ 51/128 ∧ (2/3)*P < 8/27 := by
  constructor <;> linarith only [hc,hv,price (1/3)]

theorem gainFloor (P R E : ℝ) (p : P ≤ 577/1224)
    (s : (1-1/3)*(17/36 : ℝ) ≤ 2*(1/3)*P+(1+2*(1/3))*R+3*E) :
    1/612 ≤ 5*R+9*E := by linarith
#print axioms spread
#print axioms thirds
#print axioms quarters
#print axioms gainFloor
end Blocks

namespace Blocks
theorem balanced (P R E L : ℝ) (p : P ≤ 577/1224)
    (s : (1-1/3)*L ≤ 2*(1/3)*P+(1+2*(1/3))*R+3*E) :
    2*(L-577/1224) ≤ 5*R+9*E := by linarith

theorem four (P R E : ℝ) (p : P ≤ 51/128)
    (s : (1-1/4)*(9/32 : ℝ) ≤ 2*(1/4)*P+(1+2*(1/4))*R+3*E) :
    1/128 ≤ R+2*E := by linarith

theorem clones (P linear quadratic cubic : ℝ)
    (hp : P + linear + 3*quadratic + cubic ≤ P)
    (hm : P - linear + 3*quadratic - cubic ≤ P) :
    quadratic ≤ 0 := by linarith

#print axioms balanced
#print axioms four
#print axioms clones
end Blocks
