import Ranks
import Shared
import Balance
import Fractional

namespace Beacon
noncomputable section
set_option maxHeartbeats 1600000

-- Six times the four-point inequality, with a real variable u = 1 - overlap.
def cost (n m l u : ℝ) :=
  12*(1-u) + n*(12*u) + m*(min (12*u) 6) + l*(min (12*u) 3)

lemma endpoints {n m l u D : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h0 : 12 ≤ D) (h1 : 9+3*(n+m+l) ≤ D) (h2 : 6+6*(n+m)+3*l ≤ D)
    (h3 : 12*n+6*m+3*l ≤ D) : cost n m l u ≤ D := by
  unfold cost
  rcases le_total u (1/4) with q|q
  · rw [min_eq_left (by linarith : 12*u ≤ 6),min_eq_left (by linarith : 12*u ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-4*u by linarith),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*u by linarith)]
  rw [min_eq_right (by linarith : 3 ≤ 12*u)]
  rcases le_total u (1/2) with v|v
  · rw [min_eq_left (by linarith : 12*u ≤ 6)]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2-4*u by linarith),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*u-1 by linarith)]
  rw [min_eq_right (by linarith : 6 ≤ 12*u)]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2-2*u by linarith),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*u-1 by linarith)]

lemma rankDemand (n m l : Nat) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    cost n m l u ≤ (Ranks.demand n m l : ℝ) := by
  apply endpoints hu hu1
  all_goals
    unfold Ranks.demand
    norm_cast
    omega

lemma caps {b u : ℝ} (h : b ≤ u) :
    2*b-b^2 ≤ min (2*u) 1 ∧ 2*b-2*b^2 ≤ min (2*u) (1/2) := by
  constructor
  · apply le_min <;> linarith [sq_nonneg b,sq_nonneg (b-1)]
  · apply le_min <;> linarith [sq_nonneg b,sq_nonneg (b-1/2)]

lemma pairSquare {p m v r s : ℝ}
    (h : (m+v)^2 ≤ p) (h3 : r = min m s) :
    (s-r)^2 + v^2 + 2*m*v + 2*s*m ≤ s^2 + p := by
  rcases le_total m s with e|e
  · rw [min_eq_left e] at h3; rw [h3]; linarith
  rw [min_eq_right e] at h3; rw [h3]; linarith [sq_nonneg (s-m)]

lemma support {t a x d h : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (_hd : 0 ≤ d) (hx : x = a-t) (hst : t ≤ a)
    (hh : h ≤ 2/9) (hc : h ≤ d-d^2/3) :
    a^3*h-t*a^2*d + a*x^2/8 ≤ a*x^2-x^3/3 := by
  have h0 : 0 ≤ x := by linarith
  have h1 : x ≤ a := by linarith
  have hsq : a^3*h-t*a^2*d ≤ 3*a*x^2/4 := by
    rw [show t = a-x by linarith]
    linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg ha 3),
      mul_nonneg ha (sq_nonneg (a*d-3*x/2))]
  rcases le_total x (3*a/8) with k|k
  · linarith only [hsq,mul_le_mul_of_nonneg_right k (sq_nonneg x)]
  have hs : a^3*h-t*a^2*d ≤ 2*x*a^2/9 := by
    have e : h ≤ d := by linarith [sq_nonneg d]
    have m := mul_le_mul_of_nonneg_left e (mul_nonneg ht (sq_nonneg a))
    rw [show t = a-x by linarith] at m ⊢
    linarith only [m,mul_le_mul_of_nonneg_left hh (mul_nonneg h0 (sq_nonneg a))]
  have q : 0 ≤ x*(x-3*a/8)*(a-x) :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr k)) (sub_nonneg.mpr h1)
  linarith only [hs,q,mul_nonneg h0 (mul_nonneg ha (sub_nonneg.mpr k)),
    mul_nonneg h0 (sq_nonneg a)]

theorem payment {t a D J h d e : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hh : h ≤ 2/9) (hc : h ≤ d-d^2/3)
    (hy : a < t → (t-a)*D - J ≤ a*(t-a)^2 + (t-a)^3/3 + e) :
    (t-a)*(a^2+D)-J + a^3*h-t*a^2*d + a*(max (a-t) 0)^2/8 ≤
    (t^3-a^3)/3 + (if a < t then e else 0) := by
  by_cases g : a < t
  · rw [if_pos g,max_eq_right (by linarith : a-t ≤ 0)]
    linarith only [hy g,mul_le_mul_of_nonneg_left (show h ≤ d by linarith [sq_nonneg d])
      (pow_nonneg ha 3),mul_le_mul_of_nonneg_right g.le (mul_nonneg (sq_nonneg a) hd)]
  rw [if_neg g,max_eq_left (by linarith : 0 ≤ a-t)]
  linarith only [support ha ht hd rfl (le_of_not_gt g) hh hc, hJ,
    mul_nonneg (sub_nonneg.mpr (le_of_not_gt g)) hD]

theorem cube {a y d b C : ℝ} (h : y*d-C ≤ a*y^2+y^3/3)
    (he : b^2=a^2+d) (hb : b=a+y) :
    2*b^3+a^3 ≤ 3*(a^3+a*d+C) := by
  subst b
  linarith only [h, congrArg (fun z => (a+y)*z) he]

#print axioms endpoints
#print axioms rankDemand
#print axioms caps
#print axioms pairSquare
#print axioms support
#print axioms payment
#print axioms cube
end
end Beacon

namespace Beacon
noncomputable section
lemma contact {w v s r : ℝ} (hs : 0 < s) (hw : w ≤ v*r/2) :
    w ≤ v^2/(2*s) + s*r^2/8 := by
  have g : v*r/2 ≤ v^2/(2*s)+s*r^2/8 := by
    by_contra! h
    have ineq := mul_lt_mul_of_pos_left h (show 0 < 8*s by positivity)
    have eq : 8*s*(v^2/(2*s)+s*r^2/8) = 4*v^2+s^2*r^2 := by field_simp; ring
    rw [eq] at ineq
    linarith [sq_nonneg (2*v-s*r)]
  exact hw.trans g

lemma shift {x t u v : ℝ} (hp : 0 < x) (ht : t ≤ x)
    (hh : t*x-u ≤ v) : (1-t/x)*(t*x-u) ≤ (1-t/x)*v := by
  exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa)))

lemma star {t S : ℝ} (hs : 0 < S) :
    (S-t)*t = (1-t/S)*(t*S) := by field_simp; ring

lemma blend {a b c d x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ (1-x)*((1-y)*a+y*b)+x*((1-y)*c+y*d) := by
  have e := sub_nonneg.mpr hx'
  have f := sub_nonneg.mpr hy'
  positivity

lemma sumUp {a b c r s t p R u v w : ℝ}
    (idn : 9*p-5+2*R = u+v+w)
    (h1 : u ≤ (c^3-a^3)/3+r)
    (h2 : v ≤ (a^3-b^3)/3+s)
    (h3 : w ≤ (b^3-c^3)/3+t) :
    9*p-5+2*R ≤ r+s+t := by linarith
#print axioms contact
#print axioms shift
#print axioms star
#print axioms blend
#print axioms sumUp
end
end Beacon
namespace Beacon
lemma erase {h h' D D' J J' b y e : ℝ}
    (hh : J-J'=b*(D-D')-(h-h'))
    (hg : h-h' ≤ (b-y)*(D-D')+e) :
    y*D-J ≤ y*D'-J'+e := by linarith
lemma threshold {s y m t : ℝ}
    (hs : 2*y ≤ s) (ht : t ≤ s) (hm : s-y ≤ m) : t ≤ 2*m := by linarith
#print axioms erase
#print axioms threshold
end Beacon
