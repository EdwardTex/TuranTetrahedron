import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Rect
set_option maxHeartbeats 1200000
-- Singleton masses a,b,c; wedge masses i,j,k, missing the corresponding
-- edge.  z denotes triangles. Relabel to make a a largest singleton.
theorem three {a b c i j k z : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hz : 0 ≤ z) (hab : b ≤ a) (hac : c ≤ a) :
    (a+b+c+2*(i+j+k)+3*z)^2 ≤
    5*(a^2+b^2+c^2+2*(a*(j+k)+b*(i+k)+c*(i+j))+2*z*(a+b+c)+(i+j+k+z)^2+z^2) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) hj
  have h₂ := mul_nonneg (sub_nonneg.mpr hac) hk
  have h₃ : 0 ≤ (b+c)*(i+j+k+z) := by positivity
  linarith [sq_nonneg (2*a-(b+c)/2-(i+j+k)+z),sq_nonneg (b-c),sq_nonneg (b+c)]

theorem aggregate {g u p m J : ℝ} (hu : 0 ≤ u)
    (h : J ≤ 3*p) (hc : (3*m)^2 ≤ 5*J) :
    3*m^2 ≤ 5*p ∧ u^2*(g-5*u/12) ≤ g^2*u*p+g*u^2*(1-m) := by
  have hm : 3*m^2 ≤ 5*p := by linarith
  constructor
  · exact hm
  · linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ g^2*u by positivity),
              mul_nonneg hu (sq_nonneg (6*g*m-5*u))]

end Rect

namespace Interlock
set_option maxHeartbeats 1800000
noncomputable section

-- q = r², c = 1 - l / max(1,u)
theorem localFee {b u r l l' h m T P : ℝ}
    (hu : 0 ≤ u) (hb : u ≤ b) (hr : 0 ≤ r)
    (hm0 : 0 ≤ m) (hm : m = u^2 - r^2)
    (hh : h ≤ (b^3-u^3)/3 + u*r^2 - 2*r^3/3)
    (hl : l-l' ≤ b-u) (ht : 0 ≤ T) (hp : 0 ≤ P)
    (hf : l'*m ≤ T+u*P) :
    let c := 1-l/max 1 u
    m+h-2*b^3/3-T-P+(b-u)^3/3 ≤
      c*u^2 - 2*u^3/3 + (max (u-c) 0)^3/3 := by
  let k := max 1 u
  have h1 : 1 ≤ k := le_max_left _ _
  have h2 : u ≤ k := le_max_right _ _
  have h3 : 0 < k := by linarith
  have h4 : l*m ≤ k*(T+P+(b-u)*u^2) := by
    have hn : 0 ≤ b-u := by linarith
    have h5 : (l-l')*m ≤ (b-u)*u^2 := by
      exact mul_le_mul hl (by nlinarith) hm0 hn
    linarith [mul_nonneg (sub_nonneg.mpr h1) ht,
      mul_nonneg (sub_nonneg.mpr h2) hp,
      mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ (b-u)*u^2 by positivity)]
  have h6 : (l/k)*m ≤ T+P+(b-u)*u^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h3, mul_comm _ k]
    exact h4
  let c := 1-l/k
  let t := max (u-c) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : u-c ≤ t := le_max_left _ _
  have h7 : (u-c)*r^2 - 2*r^3/3 ≤ t^3/3 := by
    calc
      _ ≤ t*r^2-2*r^3/3 := sub_le_sub (mul_le_mul_of_nonneg_right ht1 (sq_nonneg r)) le_rfl
      _ ≤ _ := by linarith only [mul_nonneg (sq_nonneg (t-r)) (show 0 ≤ t+2*r by positivity)]
  change _ ≤ c*u^2-2*u^3/3+t^3/3
  rw [hm] at h6 ⊢
  dsimp [c] at h7 ⊢
  linarith [mul_nonneg hu (sq_nonneg (b-u))]

theorem cap {l u : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let c := 1-l/max 1 u
    let C := 1-l
    let z := min u C
    c*u^2-2*u^3/3+(max (u-c) 0)^3/3 ≤ C*z^2-2*z^3/3 := by
  dsimp
  rcases le_total u 1 with hx|hx
  · rw [max_eq_left hx, div_one]
    rcases le_total u (1-l) with hh|hh
    · rw [min_eq_left hh,max_eq_right (sub_nonpos.mpr hh)]
      norm_num
    rw [min_eq_right hh,max_eq_left (sub_nonneg.mpr hh)]
    have hp := sub_nonneg.mpr hh
    linarith [mul_nonneg (show 0 ≤ 1-l by linarith) (sq_nonneg (u-(1-l))),
      show 0 ≤ (u-(1-l))^3 by positivity]
  have hp : 0 < u := by linarith
  have hw : 0 ≤ l/u := by positivity
  have hw' : l/u ≤ l := by rw [div_le_iff₀ hp]; nlinarith
  rw [max_eq_right hx, min_eq_right (by linarith : 1-l ≤ u),
      max_eq_left (by linarith : 0 ≤ u-(1-l/u))]
  have hw2 : (l/u)^2 ≤ l := by nlinarith
  have hw3 := pow_le_pow_left₀ hw hw' 3
  have e := congrArg (fun y : ℝ => y*u) (div_mul_cancel₀ l hp.ne')
  dsimp at e
  have ht := sub_nonneg.mpr hx
  linarith [mul_nonneg ht (sub_nonneg.mpr hw2),
    mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ 1-l/u by linarith),
    mul_nonneg (sq_nonneg l) (show 0 ≤ 1-2*l/3 by linarith),
    show 0 ≤ (u-1)^3 by positivity]

def capacity (a y : ℝ) := max (y-(1-a)) 0 / a

lemma caprange {a y : ℝ} (ha : 0 < a) (hy : y ≤ 1) :
    0 ≤ capacity a y ∧ capacity a y ≤ 1 ∧ (1-capacity a y)*a ≤ 1-y := by
  unfold capacity
  have e := div_mul_cancel₀ (max (y-(1-a)) 0) ha.ne'
  have hm := le_max_left (y-(1-a)) 0
  refine ⟨by positivity, (div_le_iff₀ ha).mpr ?_, by linarith⟩
  exact max_le (by linarith) (by linarith)

lemma capacity_add {a y z : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    capacity a y + capacity a z ≤ max (1 - (1-y-z)/a) 0 := by
  unfold capacity
  rw [← add_div]
  by_cases h : y ≤ 1-a ∧ z ≤ 1-a
  · rw [max_eq_right (sub_nonpos.mpr h.1), max_eq_right (sub_nonpos.mpr h.2),
      add_zero,zero_div]
    exact le_max_right _ _
  apply le_trans _ (le_max_left _ _)
  rw [div_le_iff₀ ha,sub_mul,div_mul_cancel₀ _ ha.ne']
  rcases le_total y (1-a) with h1|h1
  · have h2 : 1-a ≤ z := le_of_not_ge (fun h2 => h ⟨h1,h2⟩)
    rw [max_eq_right (sub_nonpos.mpr h1),max_eq_left (sub_nonneg.mpr h2)]
    linarith
  rw [max_eq_left (sub_nonneg.mpr h1)]
  rcases le_total z (1-a) with h2|h2
  · rw [max_eq_right (sub_nonpos.mpr h2)]; linarith
  rw [max_eq_left (sub_nonneg.mpr h2)]; linarith

lemma cube_unit {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : x^3 ≤ x := by
  linarith [mul_nonneg h (mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1+x by positivity))]

theorem two {y z v : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h : y+z ≤ max (1-v) 0) :
    v-v^2+(y^3+z^3)/3 ≤ 1/3 := by
  rcases le_total v 0 with hv|hv
  · rw [max_eq_left (by linarith : 0 ≤ 1-v)] at h
    linarith [cube_unit hy hy',cube_unit hz hz',sq_nonneg v]
  rcases le_total v 1 with hv1|hv1
  · rw [max_eq_left (by linarith : 0 ≤ 1-v)] at h
    linarith [pow_le_pow_left₀ (add_nonneg hy hz) h 3,
      show 0 ≤ y*z*(y+z) by positivity, show 0 ≤ v^3 by positivity]
  rw [max_eq_right (by linarith : 1-v ≤ 0)] at h
  linarith [cube_unit hy hy',cube_unit hz hz',mul_nonneg hv (sub_nonneg.mpr hv1)]

theorem monotone {g s G S : ℝ} (h : 0 ≤ s) (h' : s ≤ S)
    (hg : g ≤ G) (hG : S ≤ G) :
    s^2*(g-5*s/12) ≤ S^2*(G-5*S/12) := by
  have hS := h.trans h'
  have he := sub_nonneg.mpr h'
  have h1 := sub_nonneg.mpr hG
  linarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hg),
    mul_nonneg he (mul_nonneg (add_nonneg hS h) h1),
    mul_nonneg he (sq_nonneg S),mul_nonneg he (mul_nonneg hS h),
    mul_nonneg he (mul_nonneg h he),mul_nonneg he (mul_nonneg hS he),
    mul_nonneg he (mul_nonneg (add_nonneg hS h) he),mul_nonneg he (sq_nonneg s)]
end
end Interlock
#print axioms Interlock.localFee
#print axioms Interlock.cap
#print axioms Interlock.two
#print axioms Interlock.capacity_add
#print axioms Interlock.monotone
#print axioms Rect.three
#print axioms Rect.aggregate

namespace Interlock
set_option maxHeartbeats 1800000
theorem available {a y z : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    a^2*((capacity a y)^3 + (capacity a z)^3)/3 ≤
      a^2/3-a*(1-y-z)+(1-y-z)^2 := by
  obtain ⟨h1,h2,_⟩ := caprange ha hy'
  obtain ⟨h3,h4,_⟩ := caprange ha hz'
  have hk := two h1 h2 h3 h4 (capacity_add ha ha' hy hz)
  have hd := div_mul_cancel₀ (1-y-z) ha.ne'
  linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg a),
    congrArg (fun t : ℝ => t^2) hd,congrArg (fun t : ℝ => t*a) hd]
end Interlock
#print axioms Interlock.available
