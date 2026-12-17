import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Shadow
set_option maxHeartbeats 1500000
-- h is one third of the internal density, t is a covering pair density.
theorem tangent {z t h : ℝ} (hz : 0 ≤ z) (ht : 3*t=z^2)
    (hh : 3*(t-h) ≥ z*t) (u : ℝ) (hu : 0 ≤ u) :
    t-h ≥ u*t-4*u^3/9 := by
  have a := mul_nonneg (sq_nonneg (z-2*u)) (show 0 ≤ z+u by linarith)
  have b := congrArg (fun q : ℝ => (z-3*u)*q) ht
  dsimp at b
  linarith
theorem contradictionAtMax {d k V : ℝ}
    (hk : 0 < k) (he : k^2=3*d)
    (l : 27*d^2 ≤ k*V) (u : V < 9*k*d) : False := by
  have e := congrArg (fun t : ℝ => 9*t*d) he
  dsimp at e
  linarith [mul_lt_mul_of_pos_left u hk]

theorem chord {m : ℝ} (hm : 45/100 ≤ m) (hm' : m ≤ 1) :
    (45/100 : ℝ)*(m^2/2+312/1000*m^3) - (405/10000)*m ≥
      (45/100+m)*(268/1000*m-80/1000+m^3/2000) := by
  have t := mul_nonneg (sq_nonneg (m-55/100))
    (show 0 ≤ 9433/50000 + 351/2500*(m-55/100) by linarith)
  have u : m^3 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm')]
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ 45/100+m by linarith)
  linarith

theorem envelope {d t g j h v : ℝ} (hg : 0 ≤ g) (hu : g ≤ 1)
    (j0 : g^2 ≤ j) (j1 : j ≤ 2*t)
    (h0 : h ≤ 188/1000) (h1 : ∀ x : ℝ, 0 ≤ x → d-h ≥ x*d - 4*x^3/9)
    (v1 : ∀ x : ℝ, 0 ≤ x → t-v ≥ x*t - 4*x^3/9)
    (cov : v ≤ t-j/2 + 188/1000*g^3+(1-g)*(j-g^2)+g/2*(2*t-j)) :
    g*d+g^3/2000 ≤ (d-h)+(t-v) := by
  have a := h1 g hg
  have b := v1 g hg
  have e := mul_nonneg (sq_nonneg g) hg
  by_cases s : g ≤ 1/3
  · by_cases r : g^2 ≤ t
    · linarith [mul_le_mul_of_nonneg_left r hg]
    have z := mul_le_mul_of_nonneg_left j1 (show 0 ≤ 1-3*g by linarith)
    have w := mul_le_mul_of_nonneg_left (le_of_not_ge r) (show 0 ≤ 1-2*g by linarith)
    linarith
  have f : t-v ≥ g^2/2+312/1000*g^3-g*t := by
    linarith [mul_le_mul_of_nonneg_left j0 (show 0 ≤ 3*g-1 by linarith)]
  rcases le_total g (45/100) with m|m
  · linarith [mul_le_mul_of_nonneg_right m (sq_nonneg g),sq_nonneg g]
  have p : g*d - (d-h) ≤ 268/1000*g-80/1000 := by
    rcases le_total d (268/1000) with k|k
    · linarith [h1 (45/100) (by norm_num),mul_le_mul_of_nonneg_left k (sub_nonneg.mpr m)]
    · linarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hu)]
  have q : 268/1000*g-80/1000+g^3/2000 ≤ t-v := by
    apply le_of_mul_le_mul_left _ (show 0 < 45/100+g by linarith)
    linarith [chord m hu,mul_le_mul_of_nonneg_left (v1 (45/100) (by norm_num)) hg]
  linarith

-- A completely division-free final scalar step for d > 0.
theorem combine {d h v p r g u j b f err total : ℝ}
    (hd : 0 < d) (hc : u ≤ d*p)
    (hs : d*g ≤ d*(d-h)+u-d*v)
    (rain : j ≤ g+2*r) (hb : b ≤ f)
    (eq : 9*total = 5 + h+v+b+j-d-p-f-2*r+err) :
    total ≤ 5/9 + err/9 := by
  have t : g ≤ d-h+p-v := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  linarith
#print axioms tangent
#print axioms contradictionAtMax
#print axioms envelope
#print axioms combine
end Shadow

namespace Shadow
theorem net {d h v p r g u j b f err total fee refund rebate : ℝ}
    (hd : 0 < d)
    (hs : d*g + fee ≤ d*(d-h)+u-d*v)
    (rain : j ≤ g+2*r-refund) (hb : b ≤ f-rebate)
    (eq : 9*total = 5 + h+v+b+j-d-p-f-2*r+err) :
    d*(9*total-5-err+refund+rebate)+fee ≤ u-d*p := by
  linarith [mul_le_mul_of_nonneg_left rain hd.le,
     mul_le_mul_of_nonneg_left hb hd.le,congrArg (fun x : ℝ => d*x) eq]
#print axioms net
end Shadow
