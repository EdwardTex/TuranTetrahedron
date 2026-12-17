import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ArcTrace
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type}
-- Repeated arguments denote independent copies of a type.
structure Table (V : Type) where
  H : V → V → V → Prop
  rot : ∀ i j k, H i j k → H j k i
  swap : ∀ i j k, H i j k → H j i k
  ban : ∀ i j k l, H i j k → H i j l → H i k l → H j k l → False
def Independent (m : Table V) (i j : V) (s : V → Prop) :=
  ∀ a b, s a → s b → m.H i a b → m.H j a b → False

lemma common (m : Table V) (i j : V) : Independent m i j (m.H i j) :=
  fun a b => m.ban i j a b
lemma antisym (m : Table V) (i j : V) (h : m.H i i j) (g : m.H j j i) : False := by
  exact m.ban i i j j h h (m.rot _ _ _ (m.rot _ _ _ g)) (m.rot _ _ _ (m.rot _ _ _ g))
lemma noLoop (m : Table V) (i : V) : ¬ m.H i i i := fun h => antisym m i i h h
lemma source (m : Table V) (i j k : V) (x : m.H i i j) (y : m.H i i k) :
    ¬ m.H i j k := fun h => m.ban i i j k x y h h
lemma embed (m : Table V) (i j : V) : Independent m i j (m.H i i) :=
  fun a b x y h _ => source m i a b x y h

variable [Fintype V]
open scoped Classical
def mass (w : V → ℝ) (s : V → Prop) : ℝ := ∑ i, if s i then w i else 0
def degree (m : Table V) (w : V → ℝ) (i j : V) := mass w (m.H i j)
def Maximum (m : Table V) (w : V → ℝ) :=
  ∀ i j s, Independent m i j s → mass w s ≤ degree m w i j

theorem diagonal (m : Table V) (w : V → ℝ) (hm : Maximum m w) (i j : V) :
    degree m w i i ≤ degree m w i j :=
  hm i j _ (embed m i j)
theorem row (m : Table V) (w : V → ℝ) (hm : Maximum m w) (i j : V)
    (hw : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) (e : m.H i i j) :
    2 * degree m w i i ≤ 1 := by
  have h : degree m w i i + degree m w i j ≤ 1 := by
    unfold degree mass
    rw [← Finset.sum_add_distrib,← h1]
    apply Finset.sum_le_sum
    intro k _
    by_cases g : m.H i i k
    · simp [g,source m i j k e g]
    · by_cases f : m.H i j k
      · simp [f,g]
      · simpa [g,f] using hw k
  linarith only [h,diagonal m w hm i j]

theorem sumTrace (w : V → ℝ) (h : V → V → ℝ) (p : ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * (p - h i i)) + (∑ i, w i * h i i) = p := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, sub_add_cancel, ← Finset.sum_mul, hw, one_mul]

-- Extremal one-vertex addition and the link-star replacement.
theorem linkImprove {p a t : ℝ} (ht : 0 < t) (hp : 0 ≤ p)
    (ha : a ≤ 1) (gain : 3*t < a-p) :
    p < (1-t)^3*p + 3*t*(1-t)^2*a := by
  have e : 0 < 3*t*(a-p-3*t) := by exact mul_pos (by positivity) (by linarith)
  have e1 : 0 ≤ t^2 * (1-a) := mul_nonneg (sq_nonneg _) (by linarith)
  have e2 : 0 ≤ t^2 * (3-t) * p :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hp
  have ap : 0 < a := by linarith
  linarith only [e,e1,e2,show 0 ≤ t^2 by positivity,show 0 ≤ t^3*a by positivity]

theorem swapGain {m gap old new : ℝ} (hm : 0 < m) (hgap : m < gap)
    (gain : 2*m*gap-2*m^2 ≤ new-old) : old < new := by
  linarith only [gain,mul_pos hm (sub_pos.mpr hgap)]

theorem cost {e d gain old new : ℝ} (id : new = old+e-2*d+2*gain)
    (bound : new ≤ old) : e ≤ 2*(d-gain) := by linarith only [id,bound]

-- Sum of two pointwise certificate bounds after expectation.
theorem glue {a s5 s6 potential r5 r6 : ℝ}
    (p5 : a + s5 + potential ≤ r5) (p6 : s6 - potential ≤ r6)
    (h5 : 0 ≤ s5) (h6 : 0 ≤ s6) : a ≤ r5 + r6 := by linarith

theorem distance {p x y h : ℝ} (a : x ≤ h) (b : y ≤ h) :
    |(p-x)-(p-y)| ≤ (p-x)+(p-y)-2*(p-h) := by
  apply abs_le.mpr
  constructor <;> linarith

theorem final_bound {p a t : ℝ} (hp : 5/9 ≤ p) (id : t+a=p)
    (ha : a ≤ (254360568299372552880:ℝ)/720000000000000000000) :
    91/450 + (p-5/9) < t ∧ 1/5 < t := by
  constructor <;> linarith

theorem deviation {v d : ℝ} (lo : 1/20 ≤ v) (hi : v ≤ 26/100) :
    (9/20)*(d-5/9) - (189/100)*max 0 (5/9-d) ≤ v*(9*d-5) := by
  rcases le_total (5/9) d with h|h
  · rw [max_eq_left (by linarith : 5/9-d ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith : 0 ≤ 5/9-d)]
    linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)]

theorem radius {p q : ℝ} (hp : 5/9 ≤ p) (hq : 2*q ≤ 1) :
    1/18 ≤ p - q := by linarith

end
end ArcTrace
