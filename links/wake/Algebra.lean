import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Wake

theorem fourthCost (q i m : ℝ) (h : 1/3 ≤ q) (hm : 0 < m)
    (hin : 2/3 ≤ i) (mass : q+i+m = 1) : False := by linarith

-- The cost of an almost simplicial root, with all outgoing masses at least 1/3.
theorem rootBound (p q i m z t eps : ℝ) (mass : q+i+m=1)
    (balance : 1-p=q^2+2*z+t) (hz : i/3 ≤ z) (ht : m^2-t ≤ eps) :
    p + (q-1/3)^2 + (m-1/3)^2 ≤ 5/9+eps := by linarith

-- Later neighbours of x form a clique. Earlier common neighbours pay by their
-- later-neighbour mass r. l is their integral; b is earlier-neighbour mass.
theorem split (p q i m t b r l : ℝ)
    (mass : q+i+m=1) (balance : 1-p=q^2+2*i*q+t)
    (allN : m=b+r) (clique : t=r^2+2*l) :
    1-p-2*q+2*q^2 = (q-r)^2-2*(q*b-l) := by
  rw [balance, clique]
  have hi : i = 1-q-(b+r) := by linarith
  rw [hi]
  ring

theorem localCap (q c m t : ℝ) (small : c ≤ q) (large : q < m)
    (edges : t ≤ 2*c*m-c^2) : t-2*q*m+q^2 ≤ 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 2*m-q-c by linarith)]

theorem localStrict (q c m t : ℝ) (small : c < q) (large : q < m)
    (edges : t ≤ 2*c*m-c^2) : t-2*q*m+q^2 < 0 := by
  nlinarith [mul_pos (sub_pos.mpr small) (show 0 < 2*m-q-c by linarith)]

theorem terminal (q r inside outside : ℝ)
    (eq : (q-r)^2=2*(inside+outside)) (known : inside=(q-r)^2/2) :
    outside = 0 := by linarith

theorem component (q a : ℝ) :
    q^2 + 2*q*(a-q) = 2*q*a-q^2 := by ring

theorem exclusion (p q k : ℝ) (hq : 0 < q) (small : q < 1/3)
    (upper : p < 29/50) (const : 1-p-2*q+2*q^2 = 0)
    (count : 1-2*q=2*q-k*q^2) (casesK : k ≤ 2 ∨ 3 ≤ k) : False := by
  have h : 3/10 < q := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 3/10-q by linarith) (show 0 ≤ 7/10-q by linarith)]
  rcases casesK with h'|h'
  · nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg q),
      mul_pos (show 0 < q-3/10 by linarith) (show 0 < 17/10-q by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg q),
      mul_pos (show 0 < 1-3*q by linarith) (show 0 < 1-q by linarith)]

-- A quantitative bound for nonuniform blank degrees.
theorem transport (a f d u v : ℝ) (ha : 0 ≤ a) (hf : 0 ≤ f) (h : a+u-v ≤ d) :
    a*f + a^2 ≤ d*(f+a) + max (v-u) 0 * (f+a) := by
  have h' : a ≤ d+max (v-u) 0 := by linarith [le_max_left (v-u) (0:ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right h' (add_nonneg hf ha)]

#print axioms rootBound
#print axioms fourthCost
#print axioms split
#print axioms localCap
#print axioms localStrict
#print axioms terminal
#print axioms component
#print axioms exclusion
#print axioms transport
end Wake

namespace Wake
theorem imperfect (a f d u v e : ℝ) (ha : 0 ≤ a) (hf : 0 ≤ f) (he : 0 ≤ e)
    (cap : f+a ≤ 1) (h : a+u-v-e ≤ d) :
    a*f + a^2 ≤ d*(f+a) + max (v-u) 0 + e := by
  have h' : a ≤ d+max (v-u) 0+e := by linarith [le_max_left (v-u) (0:ℝ)]
  have hn : 0 ≤ max (v-u) 0 + e := by linarith [le_max_right (v-u) (0:ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right h' (add_nonneg hf ha),
     mul_le_mul_of_nonneg_left cap hn]

theorem uniform (a2 high low flow gain loss err variation eta : ℝ)
    (threshold : 0 < eta) (split : a2 + flow = high + low) (small : low ≤ eta)
    (balance : high ≤ gain+variation+loss)
    (path : gain ≤ flow+4*err) (cross : eta*loss ≤ 4*err) :
    a2 ≤ eta+variation+4*err+4*err/eta := by
  linarith [(le_div_iff₀ threshold).mpr (show loss*eta ≤ 4*err by linarith)]

#print axioms imperfect
#print axioms uniform
end Wake
