import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace RowLimit
set_option maxHeartbeats 2000000

lemma neighborhood {s m e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (h : s^4 ≤ 54*m*s^2 + e^2) : s^2 ≤ 54*m + e := by
  by_contra! t
  nlinarith [mul_pos (sub_pos.mpr t) (show 0 < s^2 by linarith)]

lemma gap {d r B A T G : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ A) (ht : 0 ≤ T) (_hr : 0 ≤ r) (hr' : r^2=3*T)
    (hb : d^2 ≤ 54*B+r) (hc : B^2 ≤ 54*A+r)
    (hg : A/4+T/12 ≤ G) : d^8/536870912 ≤ G := by
  by_contra! bad
  have h4 : d^4 ≤ d^2 := by nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 1-d^2 by nlinarith)]
  have h8 : d^8 ≤ d^4 := by
    nlinarith [mul_nonneg (show 0 ≤ d^4 by positivity) (show 0 ≤ 1-d^4 by nlinarith)]
  have r1 : r < d^4 / 3800 := by
    by_contra! t
    nlinarith [pow_le_pow_left₀ (by positivity) t 2]
  have b1 : d^2/55 ≤ B := by linarith [sq_nonneg d]
  have b2 := pow_le_pow_left₀ (by positivity) b1 2
  linarith [show 0 ≤ d^4 by positivity]

lemma rises {a p q : ℝ} (ha : 1 ≤ a)
    (hq : 0 ≤ q) (e : p+q=1) :
    a/2+14/100+1/100 ≤ a*q^2+q^3/3+(a+q)*p^2+p^3/3 := by
  have eq : q = 1-p := by linarith
  subst q
  linarith [mul_nonneg (show 0 ≤ a-1 by linarith) (sq_nonneg (p-1/2)),
    mul_nonneg hq (sq_nonneg (p-1/2)),sq_nonneg (p-1/2+1/16),sq_nonneg (p-1/2)]
lemma below {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    a^3/3+1/100 ≤ a/2+1/12 := by
  nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) ha]
lemma middle {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 13/10) :
    a^3/3 ≤ a/2+14/100 := by
  nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ (13/10)^2 by nlinarith)
    (show 0 ≤ a by linarith)]
#print axioms gap
#print axioms neighborhood
#print axioms rises
end RowLimit
