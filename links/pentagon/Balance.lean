import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace LoopBalance
set_option maxHeartbeats 400000
-- The two incident internal differences at a cyclic root are opposite.
theorem cancel (a b c : ℝ) (h : ∀ t : ℝ, 0 ≤ 2*t*(a+b)+t^2*c)
    (hc : 0 ≤ c) : a+b=0 := by
  have g := h (-(a+b)/(c+1))
  have hp : 0 < c+1 := by linarith
  have k := mul_nonneg g (sq_nonneg (c+1))
  have eq : (2*(-(a+b)/(c+1))*(a+b)+(-(a+b)/(c+1))^2*c)*(c+1)^2 =
      -(a+b)^2*(c+2) := by
    field_simp
    ring
  rw [eq] at k
  by_contra hb
  have hn := mul_pos (sq_pos_of_ne_zero hb) (show 0 < c+2 by linarith)
  linarith

theorem split (v z a b : ℝ) (ha : a=0 ∨ a=v) (hb : b=0 ∨ b=z)
    (p : 0 < a+b) (q : 0 < v+z-(a+b)) (h : a+b=v+z-(a+b)) :
    v=z := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> linarith

-- External Y masks allow at most one color. y0,y1 include both
-- external letter weights. p is the chance of internal color one.
theorem cycle (P w v p y0 y1 : ℝ) (hw : 0 ≤ w) (hv : w+2*v=1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hy : y0+y1 ≤ 2*v)
    (hstat : w*(1-2*p)+y1-y0=0)
    (hdeg : P ≤ w^2*p*(1-p)+w*(v+(1-p)*y0+p*y1)+2*v^2) :
    P ≤ 1/2 := by
  have h1 := mul_le_mul_of_nonneg_left hy hw
  have h2 := congrArg (fun z : ℝ => w*(p-1/2)*z) hstat
  have h3 := congrArg (fun z : ℝ => z^2) hv
  have h4 := mul_nonneg (sq_nonneg w) (mul_nonneg hp (sub_nonneg.mpr hp'))
  dsimp at h2 h3
  linarith

-- Each of the two external loop masks has at most one accepted color.
-- A,B denote their total external weights, early and late respectively.
theorem oneWay (w p A B : ℝ)
    (h1 : 2*w*p ≤ w*p+A) (h2 : 2*w*(1-p) ≤ w*p+A) (h3 : 2*w ≤ B) :
    5/2*w ≤ A+B := by linarith

theorem exclusive (w p A B : ℝ)
    (h1 : 2*w*p ≤ w+A) (h2 : 2*w*(1-p) ≤ w+A)
    (h3 : 2*w*p ≤ B) (h4 : 2*w*(1-p) ≤ B) :
    w*(1+2*|1-2*p|) ≤ A+B := by
  rcases le_total 0 (1-2*p) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

theorem charge (a b c ab ba ac ca bc cb : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : ab+ba ≤ 2) (h2 : ac+ca ≤ 2) (h3 : bc+cb ≤ 2) :
    a*(b*ab+c*ac)+b*(a*ba+c*bc)+c*(a*ca+b*cb) ≤
    2*(a*b+a*c+b*c) := by
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hc),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hb hc)]

theorem equal (a b c d : ℝ) (h : a+b+c=1) (hd : 0 ≤ d)
    (h1 : 2*(a^2+b^2+c^2)+d ≤ 2*(a*b+a*c+b*c)) :
    a=1/3 ∧ b=1/3 ∧ c=1/3 ∧ d=0 := by
  have h2 : (a-b)^2+(a-c)^2+(b-c)^2+d ≤ 0 := by linarith
  have x : a=b := by
    by_contra hh
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hh), sq_nonneg (a-c), sq_nonneg (b-c)]
  have y : a=c := by
    by_contra hh
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hh), sq_nonneg (a-b), sq_nonneg (b-c)]
  subst b; subst c
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

-- Arbitrary independent partition, B=sum of squares, Q=mean outdegree.
theorem independent (P B Q V M : ℝ) (h : 1/3 ≤ B) (hq : B ≤ Q)
    (hv : Q^2 ≤ V) (hm : B^2 ≤ M) (hp : P+3*V+M ≤ 1) :
    P ≤ 5/9 := by nlinarith

#print axioms cancel
#print axioms split
#print axioms cycle
#print axioms oneWay
#print axioms exclusive
#print axioms charge
#print axioms equal
#print axioms independent
end LoopBalance
