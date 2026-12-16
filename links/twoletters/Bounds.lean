import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoLetters
set_option maxHeartbeats 600000

theorem support (z d a : ℝ) (ha : 0 ≤ a) (h : z ≤ 1/2)
    (h' : 1/2 ≤ d → z ≤ 2*d*(1-d)) :
    z + a*d ≤ 1/2 + a/2 + a^2/8 := by
  rcases le_total (1/2 : ℝ) d with hd|hd
  · linarith [h' hd, sq_nonneg (4*d-2-a)]
  · nlinarith

theorem tournament (x y z b d : ℝ) (hx : x ≤ 1/2)
    (hy : y ≤ 1-b+b*d) (hz : z+b*d ≤ 1/2+b/2+b^2/8) :
    b*(1-b)+x+y+z ≤ 2+1/14 := by
  linarith [sq_nonneg (7*b-2)]

theorem cut (x y z p d : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : x+p*(1-p) ≤ 1/2+p/2)
    (hy : y ≤ (1-p)^2+p*d) (hz : z+p*d ≤ 1/2+p/2+p^2/8) :
    p*(1-p)+x+y+z ≤ 17/8 := by
  nlinarith

theorem neutral (x y z d : ℝ) (hx : x ≤ 1/2) (hy : y ≤ d)
    (hz : z+d ≤ 9/8) : 1/2+x+y+z ≤ 17/8 := by linarith

theorem noLast (x y l s b : ℝ) (hx : x=s/2+l*b^2/2)
    (hy : y ≤ 1-s/2+l*b^2/2) (hs : (l*b)^2 ≤ 1) :
    (1-b^2)/2+x+y ≤ 2 := by
  linarith [sq_nonneg ((l-1)*b)]

theorem first (P w v l s b x u : ℝ) (h : w+v=1)
    (hl : v*l=w) (hx : x=s/2+l*b^2/2) (hu : u ≤ 1-(s^2+(l*b)^2)/2)
    (hp : P=w^2*((1-b^2)/2)+2*w*v*x+v^2*u) :
    P ≤ 1/2 + v^2*(1-s^2)/2-w*v*(1-s) := by
  rw [hp,hx]
  have e : w^2*((1-b^2)/2)+2*w*v*(s/2+l*b^2/2)+v^2*(1-(s^2+(l*b)^2)/2)
      = 1/2 + v^2*(1-s^2)/2-w*v*(1-s) := by
    have f := congrArg (fun z : ℝ => z^2) h
    have k : (v*l-w)^2*b^2=0 := by rw [hl]; ring
    dsimp at f
    linarith
  rw [← e]
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg v)]

theorem biased (P w v s : ℝ) (h : w+v=1) (hv : 0 ≤ v) (hs : s ≤ 1)
    (hp : 5/9 ≤ P) (hb : P ≤ 1/2 + v^2*(1-s^2)/2-w*v*(1-s)) :
    2*w ≤ v := by
  have ht : 0 ≤ v*(1-s) := mul_nonneg hv (by linarith)
  by_contra! h'
  linarith [sq_nonneg (v*(1-s)-1/3),
    mul_nonneg (show 0 ≤ 1/3-(v-w) by linarith) ht,
    mul_pos (show 0 < 1/3-(v-w) by linarith)
      (show 0 < v*(1-s) by
        by_contra! g
        have z : v*(1-s)=0 := by linarith
        linarith [congrArg (fun a : ℝ => a*(v*(1+s)/2-w)) z])]

theorem both (w : ℝ) (hl : 1/2 ≤ w) (hh : w ≤ 1) :
    17/8*w*(1-w)+w^2*(2*w-1)/2 < 5/9 := by
  linarith [mul_nonneg (sq_nonneg (w-4/7)) (show 0 ≤ 1-w by linarith),
    sq_nonneg (w-4/7-1/9), sq_nonneg (w-4/7)]

theorem cap (w : ℝ) (hh : w ≤ 1)
    (he : w^2*(5/9-1/2) ≤ (1-w)^2*(5/9-(1-w))) : w ≤ 2/3 := by
  by_contra! h
  linarith [mul_pos (mul_pos (show 0 < 2*w-1 by linarith)
    (show 0 < 4-3*w by linarith)) (show 0 < 3*w-2 by linarith)]

theorem floor (w : ℝ) (hh : w ≤ 2/3) :
    (1-w)^2*(5/9-(1-w)) < w^2*(5/9-3/8) := by
  linarith [mul_nonneg (sq_nonneg (w-1/2)) (show 0 ≤ 2/3-w by linarith),
    sq_nonneg (w-1/2), sq_nonneg (w-1/2-1/100)]

theorem last (w : ℝ) (hh : w ≤ 2/3) :
    w^3+9/8*w^2*(1-w)+2*(1-w)^2*(2*w-1) < (3*w-1)*5/9 := by
  linarith [mul_nonneg (sq_nonneg (w-4/7)) (show 0 ≤ 2/3-w by linarith),
    sq_nonneg (w-4/7+1/200), sq_nonneg (w-4/7)]

#print axioms support
#print axioms tournament
#print axioms cut
#print axioms neutral
#print axioms noLast
#print axioms first
#print axioms biased
#print axioms both
#print axioms cap
#print axioms floor
#print axioms last
end TwoLetters
