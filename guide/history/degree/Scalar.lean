import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Degree
set_option maxHeartbeats 1500000
noncomputable def B (x : ℝ) := 1-x/2
noncomputable def A (x : ℝ) := x*B x

theorem triangle {x y z : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) (hu : z ≤ 1) :
    2*(B y*A z + 3/4*B z*A y + 1/2*B z*A x) ≤ 3/2 := by
  have h : A x ≤ A y := by
    unfold A B
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2-x-y by linarith)]
  have hz' : 0 ≤ B z := by unfold B; linarith
  have t := mul_le_mul_of_nonneg_left h hz'
  let a := y
  let b := z-y
  let c := 1-z
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have cert : 16*(3/4-B y*A z-5/4*B z*A y) =
      3*a^3+5*a^2*b+6*a*b^2+2*a*b*c+4*b^3+12*b^2*c+20*b*c^2+12*c^3 := by
    unfold A B
    dsimp [a,b,c]
    ring
  have s : 0 ≤ 16*(3/4-B y*A z-5/4*B z*A y) := by rw [cert]; positivity
  linarith

theorem later {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 1) :
    2*B y*A x ≤ 16/27 := by
  have t : 0 ≤ A x := by unfold A B; exact mul_nonneg hx (by linarith)
  have s := mul_le_mul_of_nonneg_right (show B y ≤ B x by unfold B; linarith) t
  have w := mul_nonneg (sq_nonneg (3*x-2)) (show 0 ≤ 8-3*x by linarith)
  unfold A B at *
  linarith

-- u denotes the sum of two nonnegative excesses. T is max degree.
theorem lowSmall {T m s u : ℝ} (ht : 0 ≤ T) (ht' : T ≤ s)
    (hu : 0 ≤ u) (hm : m^2 ≤ s^2+u) :
    2*T*m ≤ 2*T*s+u := by
  by_cases h : m ≤ s
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ m-s by linarith), sq_nonneg (m-s)]

theorem lowLarge {T m s u : ℝ} (hm : m^2 ≤ s^2+u) :
    2*T*m ≤ T^2+s^2+u := by linarith [sq_nonneg (m-T)]

theorem high {T m a u : ℝ} (ha : 0 ≤ a) (hm : 22*a ≤ m)
    (hc : m^2 ≤ 2*a^2+u) (ht : T ≤ 20*a) :
    2*T*m ≤ T^2+u := by
  have h := pow_le_pow_left₀ (show 0 ≤ 2*a by linarith) (show 2*a ≤ m-T by linarith) 2
  linarith [sq_nonneg a]

theorem twoCharges {L H R c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (h : e*L^2+c*H^2 ≤ 4*c*e*R) : L+H ≤ R+c+e := by
  have t := mul_nonneg he.le (sq_nonneg (L-2*c))
  have u := mul_nonneg hc.le (sq_nonneg (H-2*e))
  apply le_of_mul_le_mul_left _ (show 0 < 4*c*e by positivity)
  linarith

theorem lowCover {a m u v e : ℝ} (hk : m ≤ 1/3) (he : 0 ≤ e)
    (hv : v=a^2-23/40*a^3-e)
    (hc : v ≤ m*a^2-23/40*a^3+(1-m)*(2*a^2+u-m^2)) :
    m^2 ≤ a^2+3/2*e+u := by
  by_contra! h
  have t := mul_pos (show 0 < 1-m by linarith)
    (show 0 < m^2-(a^2+3/2*e+u) by linarith)
  linarith [mul_le_mul_of_nonneg_right hk he]

theorem upperCover {a m u v e : ℝ} (hk : 1/3 ≤ m) (hm : m ≤ 3/8)
    (he : 0 ≤ e) (hv : v=a^2-23/40*a^3-e)
    (hc : v ≤ m*a^2-23/40*a^3+(1+m)/2*(2*a^2+u-m^2)) :
    m^2 ≤ 12/11*a^2+3/2*e+u := by
  by_contra! h
  have t := mul_pos (show 0 < (1+m)/2 by linarith)
    (show 0 < m^2-(12/11*a^2+3/2*e+u) by linarith)
  linarith [mul_le_mul_of_nonneg_right hk he, mul_le_mul_of_nonneg_right hm (sq_nonneg a)]

theorem cubic {s b e : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hu : s ≤ 3/8) (ht : s^2 ≤ b^2+3/2*e) : s^3/2 ≤ b^3/2+27/64*e := by
  have t := mul_nonneg (sq_nonneg (s-b)) (show 0 ≤ s+2*b by linarith)
  linarith [mul_le_mul_of_nonneg_left ht hs, mul_le_mul_of_nonneg_right hu he]

theorem budget {a : ℝ} (ha : 0 ≤ a) :
    a^3/2+3*a^3/40 ≤ 23/40*a^3 ∧ (209/200*a)^3/2 ≤ 23/40*a^3 := by
  constructor <;> linarith [show 0 ≤ a^3 by positivity]

theorem cap {v : ℝ} (hv : v ≤ 1/4600) :
    (3/132 : ℝ)^3/2 ≤ (1/66)^2-v ∧ 2*(1/66 : ℝ)^2 ≤ (3/132)^2 := by
  constructor <;> linarith

#print axioms triangle
#print axioms later
#print axioms lowSmall
#print axioms lowLarge
#print axioms lowCover
#print axioms high
#print axioms twoCharges
#print axioms budget
#print axioms upperCover
#print axioms cubic
#print axioms cap
end Degree
