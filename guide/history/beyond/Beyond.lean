import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Beyond
set_option maxHeartbeats 1000000

lemma pair_balance {a u f g b : ℝ} (hyp : 5/9 < 1-b-2*g-3*(1/9-(2/3-a)/3+u))
    (id : f = 1/9+(2/3-a)-b-2*g) : 3*u < f := by linarith

lemma colorSize {p q r : ℝ} (sum : p+q+r=1)
    (h : p^2+q^2+r^2 ≤ 1/3+137/10000+1/125) :
    5/24 ≤ p ∧ p ≤ 11/24 := by
  constructor <;> nlinarith [sq_nonneg (q-r), congrArg (fun z : ℝ => z^2)
    (show q+r=1-p by linarith)]

lemma pointwise {g b s j u y : ℝ}
    (localDeg : 5/9 ≤ 1-b^2-2*g-(s+1/3)^2-2*(j/3+y))
    (indeg : j=2/3-b-s) (i : 0 ≤ j)
    (up : 0 ≤ u) (cs : y^2 ≤ j*u) (hu : 3*u < 1/1250) :
    (b-77/240)^2+2*g < 1/50 := by
  have aux : -2*y ≤ j/40+40*u := by
    rcases i.eq_or_lt with h|h
    · have := sq_nonneg y
      subst j
      nlinarith
    · apply le_of_mul_le_mul_left _ h
      nlinarith [sq_nonneg (j+40*y)]
  nlinarith [sq_nonneg (s+1/80)]

lemma roundAtom {a x : ℝ} (ha : 5/24 ≤ a) (hx : 0 ≤ x) (h : x ≤ a) :
    (5/24)*min x (a-x) ≤ 2*x*(a-x) := by
  rcases le_total x (a-x) with e|e
  · rw [min_eq_left e]
    nlinarith [mul_nonneg hx (show 0 ≤ 2*(a-x)-5/24 by linarith)]
  · rw [min_eq_right e]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*x-5/24 by linarith)]

theorem rounding {b g d p : ℝ}
    (loc : (b-77/240)^2+2*g < 1/50)
    (estimate : 5/24*d ≤ 2*g+1/125)
    (a : b-p ≤ d) (a' : p-b ≤ d) :
    d < 27/200 ∧ 0 < p ∧ p < 13/24 := by
  refine ⟨?_,?_,?_⟩
  · linarith [sq_nonneg (b-77/240)]
  · linarith [sq_nonneg (b-77/240+5/48)]
  · linarith [sq_nonneg (b-77/240-5/48)]

lemma expansion {u v w t : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : t ≤ 2*v*w) :
    -3*(v+w-u)^2+6*(u^2+v^2+w^2)+2*t ≤ 3*(u+v+w)^2 := by
  nlinarith [mul_nonneg hv hw]

lemma ideal {a b c : ℝ} (mass : a+b+c=1) (l : ℝ) (h : l=1/3-c) (_hl : 0 ≤ l) :
    a^2-a^3+(b^2-b^3)+(c^2-c^3)-2/9 = 3/4*l^3-3/4*l*(a-b)^2 := by
  have k : a=1-b-c := by linarith
  rw [k,h]
  ring

lemma improved {z v w h f : ℝ} (hz : 0 ≤ z) (hw : 0 < w) (hh : 1/4 ≤ h)
    (cs : h^2 ≤ w*v) (budget : f + 3/512*z^2*w < 1/4+6/512*z) :
    8*f+2*(3/512*z^2*w)-v < 2 := by
  have aux : 3/32*z ≤ 6*(3/512*z^2*w)+v := by
    apply le_of_mul_le_mul_left _ hw
    linarith [sq_nonneg (h-3/16*z*w), mul_nonneg (mul_nonneg hw.le hz)
      (sub_nonneg.mpr hh)]
  linarith

theorem transfer {l a b p f u d k m : ℝ} (_hl : 0 ≤ l) (hh : l ≤ 1/8)
    (hk : 0 ≤ k) (_hm : 0 ≤ m)
    (cost : f ≤ 3/4*l^3-3/4*l*(a-b)^2 -2*k-5/4*m+81/100*(k+m))
    (bridge : l^3/4+3/512*l^4 ≤ u+2*d+2*l*k)
    (id : p-5/9=f-3*u-6*d) :
    p ≤ 5/9-11/25*(k+m)-3/4*l*(a-b)^2-9/512*l^4 := by
  linarith [mul_nonneg hk (sub_nonneg.mpr hh)]
lemma rigidity {l a b p k m : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (he : 5/9 ≤ p)
    (hp : p ≤ 5/9-11/25*(k+m)-3/4*l*(a-b)^2-9/512*l^4) :
    l=0 ∧ k=0 ∧ m=0 := by
  have h := mul_nonneg hl (sq_nonneg (a-b))
  have v : l^2=0 := by nlinarith [sq_nonneg (l^2)]
  have ll : l=0 := by nlinarith
  subst l
  exact ⟨rfl,by linarith,by linarith⟩

#print axioms improved
#print axioms rigidity
#print axioms colorSize
#print axioms pointwise
#print axioms roundAtom
#print axioms rounding
#print axioms expansion
#print axioms ideal
#print axioms transfer
end Beyond
