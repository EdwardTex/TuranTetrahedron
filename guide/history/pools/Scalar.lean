import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Pools
set_option maxHeartbeats 1600000

-- Two clusters of masses g and u. b is the density of pair extensions
-- from the u side; p the missing mass in the other direction, both normalised.
theorem rectangle {g u b p : ℝ} (h : b^2 ≤ 2*p) (hu : 0 ≤ u) :
    g^2*u*p+g*u^2*(1-b) ≥ u^2*(g-u/2) := by
  linarith [mul_nonneg hu (sq_nonneg (g*b-u)),
    mul_le_mul_of_nonneg_left h (show 0 ≤ g^2*u by positivity)]

-- loss on a triple inside a single group, using a square-root variable z
theorem internal {r t w q z h S err : ℝ} (hz : 0 ≤ z)
    (he : z^2=3*q) (hc : 3*h ≤ 3*r*q-z*q)
    (hs : S ≤ t*r^2-w*q+err) :
    h+S ≤ t*r^2+err+4/9*(max (r-w) 0)^3 := by
  let x := max (r-w) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hu : r-w ≤ x := le_max_left _ _
  have hq : 0 ≤ q := by nlinarith [sq_nonneg z]
  have a := mul_nonneg (sq_nonneg (z-2*x)) (show 0 ≤ z+x by linarith)
  have b := congrArg (fun y : ℝ => (z-3*x)*y) he
  dsimp at b
  change h+S ≤ t*r^2+err+4/9*x^3
  linarith [mul_le_mul_of_nonneg_right hu hq]

-- y is target mass minus the largest mass. s is the sum of the
-- already processed tail sizes after the second largest b.
noncomputable def tail (b y s : ℝ) : List ℝ → ℝ
  | [] => 0
  | r::rs => r^2*((b+s)/2-y+r/4)+tail b y (s+r) rs

theorem tailBound (rs : List ℝ) {b y s : ℝ} (hb : 0 ≤ b)
    (hh : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ b) :
    -b * (max (y-(b+s)/2) 0)^2 ≤ tail b y s rs := by
  induction rs generalizing s with
  | nil =>
    simp only [tail]
    linarith [mul_nonneg hb (sq_nonneg (max (y-(b+s)/2) 0))]
  | cons r rs ih =>
    obtain ⟨hr,hu⟩ := hh r (by simp)
    have hi := ih (s:=s+r) (fun x hx => hh x (by simp [hx]))
    simp only [tail]
    by_cases ha : y ≤ (b+s)/2
    · rw [max_eq_right (show y-(b+s)/2 ≤ 0 by linarith)]
      rw [max_eq_right (show y-(b+(s+r))/2 ≤ 0 by linarith)] at hi
      linarith [mul_nonneg (sq_nonneg r) (show 0 ≤ (b+s)/2-y+r/4 by linarith)]
    · rw [max_eq_left (show 0 ≤ y-(b+s)/2 by linarith)]
      rcases le_total 0 (y-(b+(s+r))/2) with h|h
      · rw [max_eq_left h] at hi
        linarith [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hu))
          (show 0 ≤ y-(b+s)/2-r/4 by linarith)]
      · rw [max_eq_right h] at hi
        linarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (y-(b+s)/2)),
          mul_nonneg hr (sq_nonneg (y-(b+s)/2-r/2))]

noncomputable def phi (a b : ℝ) : ℝ := a^3/3+b^3/5

theorem big {a b t v : ℝ} (hv : 0 ≤ v) (ht : v ≤ t) (ha : t ≤ a) :
    phi a b-phi t v + (a-t)^3/5 + b^3/20 + 3*v^3/50 ≤
    a^2*(a-t)-4/9*(a-t+v/2)^3 + b^2*(a-t+b/4) := by
  unfold phi
  have hx : 0 ≤ a-t := by linarith
  linarith [mul_nonneg hv (sq_nonneg (a-t-v/2)),
    mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (a-t)),
    mul_nonneg (sq_nonneg b) hx, show 0 ≤ (a-t)^3 by positivity, show 0 ≤ v^3 by positivity]

theorem small {a b t v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ a) (hv : 0 ≤ v) (ha : a ≤ t) :
    phi a b-phi t v + (t-a)^3/5 + b^3/20 + 3*v^3/50 ≤
    a^2*(a-t)+b^2*(a-t+b/2)-2*(4/9)*(v/2)^3-b*(max (t-a-b/2) 0)^2 := by
  unfold phi
  have hy : 0 ≤ t-a := by linarith
  have s := mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg (t-a))
  have z : 0 ≤ v^3 := by positivity
  have q : 0 ≤ (t-a)^3 := by positivity
  rcases le_total (t-a-b/2) 0 with h|h
  · rw [max_eq_right h]
    linarith [mul_nonneg hb (sq_nonneg (t-a-b/2)),show 0 ≤ b^3 by positivity]
  · rw [max_eq_left h]
    linarith [show 0 ≤ b^3 by positivity]

#print axioms rectangle
#print axioms internal
#print axioms tailBound
#print axioms big
#print axioms small
end Pools

namespace Pools
set_option maxHeartbeats 1600000

-- Pooled credit on the first two groups. D denotes the net loss for
-- a color, after moving the signed errors to the other side.
noncomputable def gain (r w : ℝ) := 4/9*(max (r-w) 0)^3
noncomputable def reserve (a b t v : ℝ) :=
  phi a b-phi t v + |a-t|^3/5+b^3/20+3*v^3/50

theorem oneColor (rs : List ℝ) {a b t v D g h : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (hv : 0 ≤ v) (hvt : v ≤ t)
    (hh : ∀ r ∈ rs, 0 ≤ r ∧ r ≤ b)
    (hg : g ≤ gain a (t-v/2)) (hh' : h ≤ gain b (t-v/2)) (cap : h ≤ b^3/4)
    (sum : a^2*(a-t)+b^2*(a-t+b/2)-g-h+tail b (t-a) 0 rs ≤ D) :
    reserve a b t v ≤ D := by
  have u := tailBound rs (s:=0) (y:=t-a) hb hh
  unfold gain at hg hh'
  unfold reserve
  rcases le_total t a with hta|hat
  · rw [abs_of_nonneg (sub_nonneg.mpr hta)]
    rw [max_eq_right (show t-a-(b+0)/2 ≤ 0 by linarith)] at u
    rw [max_eq_left (show 0 ≤ a-(t-v/2) by linarith)] at hg
    linarith [big (b:=b) hv hvt hta]
  · rw [abs_of_nonpos (sub_nonpos.mpr hat)]
    have w : ∀ r : ℝ, r ≤ t → (max (r-(t-v/2)) 0)^3 ≤ (v/2)^3 := by
      intro r hr
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith) (by linarith)) 3
    rw [add_zero] at u
    linarith [small hb hba hv hat, w a hat, w b (by linarith)]

theorem cycle {a b d f x y U V W R Y E : ℝ}
    (p : reserve a b x y ≤ U) (q : reserve d f a b ≤ V)
    (r : reserve x y d f ≤ W) (eq : Y ≤ E-2*R-U-V-W) :
    Y + 2*R + (|a-x|^3+|d-a|^3+|x-d|^3)/5 + 11/100*(b^3+f^3+y^3) ≤ E := by
  unfold reserve at p q r
  linarith

-- Cauchy on the codegrees of edges in the induced hypergraph.
theorem coarse {p : ℝ} (cs : 3*p^2 ≤ 2*p) : p/3 ≤ 2/9 := by
  nlinarith [sq_nonneg (p-2/3)]
#print axioms oneColor
#print axioms cycle
#print axioms coarse
end Pools

namespace Pools
set_option maxHeartbeats 1600000
theorem bigWeighted {a b t v : ℝ} (hv : 0 ≤ v) (ht : v ≤ t) (ha : t ≤ a) :
    phi a b-phi t v + (a+t)*(a-t)^2/20 ≤
    a^2*(a-t)-4/9*(a-t+v/2)^3 + b^2*(a-t+b/4) + (-b^3/20) := by
  unfold phi
  have hx : 0 ≤ a-t := by linarith
  linarith [mul_nonneg hv (sq_nonneg (a-t-5*v/7)),
    mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (a-t)),
    mul_nonneg hv (sq_nonneg (a-t)), mul_nonneg (sq_nonneg b) hx,
    show 0 ≤ (a-t)^3 by positivity, show 0 ≤ v^3 by positivity]

theorem smallWeighted {a b t v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ a) (hv : 0 ≤ v) (ha : a ≤ t) :
    phi a b-phi t v + (a+t)*(t-a)^2/10 ≤
    a^2*(a-t)+b^2*(a-t+b/2)-2*(4/9)*(v/2)^3-b*(max (t-a-b/2) 0)^2 := by
  unfold phi
  have hy : 0 ≤ t-a := by linarith
  have s := mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg (t-a))
  have z : 0 ≤ v^3 := by positivity
  have q : 0 ≤ (t-a)^3 := by positivity
  have h1 := mul_nonneg (sq_nonneg (t-a-4*b/7)) (show 0 ≤ t-a+2*b/7 by linarith)
  have h2 : 0 ≤ b^3 := by positivity
  rcases le_total (t-a-b/2) 0 with h|h
  · rw [max_eq_right h]
    linarith [mul_nonneg hb (sq_nonneg (t-a-b/2))]
  · rw [max_eq_left h]
    linarith
theorem coverStability {x q z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (he : z^2 = 3*q) :
    x*q-z*q/6 ≤ 16/9*x^3 := by
  have b := congrArg (fun y : ℝ => (z-6*x)*y) he
  dsimp at b
  linarith [mul_nonneg (sq_nonneg (z-4*x)) (show 0 ≤ z+2*x by linarith)]
#print axioms bigWeighted
#print axioms smallWeighted
#print axioms coverStability
end Pools
