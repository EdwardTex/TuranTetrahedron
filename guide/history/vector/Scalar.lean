import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace VectorPay
set_option maxHeartbeats 2000000
-- P,Q are bounds for the first, respectively the other two edges.
theorem rates {p q : ℝ} (hp : p ≤ 1) (hq : q ≤ 7/10) (hm : p*q ≤ 49/100) :
    p+q ≤ 3/2 := by
  by_cases h : p ≤ 8/10
  · linarith
  · by_contra! u
    have h' : 0 ≤ p := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (show 3/2-p ≤ q by linarith) h',
      mul_nonneg (show 0 ≤ p-8/10 by linarith) (show 0 ≤ 1-p by linarith)]

theorem polytope {p q A B z : ℝ} (hp : p ≤ 1) (hq : q ≤ 7/10) (hs : p+q ≤ 3/2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h₁ : 10*A+5*B ≤ 10*z) (h₂ : 8*A+7*B ≤ 10*z) :
    A*p+B*q ≤ z := by
  rcases le_total A B with h|h
  · linarith [mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h)]
  · linarith [mul_le_mul_of_nonneg_left hs hb, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr h)]

noncomputable def c : ℝ := 23/40
noncomputable def L : ℝ := 9/10

theorem low {t : ℝ} (hu : t ≤ 17/20) :
    let b := 1-t/2
    let g := L*(1-20*t/17)
    t*(b+L*g) ≤ c ∧ t*(b^2+g^2) ≤ 7/10*c := by
  dsimp [c,L]
  have h := mul_nonneg (sq_nonneg (t-9/20)) (show 0 ≤ 17/20-t by linarith)
  constructor
  · linarith [sq_nonneg (t-3077/4940)]
  · linarith [sq_nonneg (t-9/20),sq_nonneg (t-12/25)]

-- High segment constraints after multiplying through by t.
def Bound (t f : ℝ) : Prop :=
  c ≤ f ∧ f ≤ 1 ∧ f+(1-c)*(f-c)/L/L ≤ c*t ∧
    f^2+((f-c)/L)^2 ≤ 7/10*c*t

theorem lineOne {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 5/2) :
    Bound t (23/100*t+69/200) := by
  unfold Bound c L
  have h := mul_nonneg (show 0 ≤ t-1 by linarith) (show 0 ≤ 5/2-t by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem lineTwo {t : ℝ} (ht : 5/2 ≤ t) (hu : t ≤ 31/10) :
    Bound t (2/15*t+44/75) := by
  unfold Bound c L
  have h := mul_nonneg (show 0 ≤ t-5/2 by linarith) (show 0 ≤ 31/10-t by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith
theorem lineThree {t : ℝ} (ht : 31/10 ≤ t) : Bound t 1 := by
  unfold Bound c L
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

-- Tangents to 2m/(1+m) at 2/5, 13/20 and 1, in units of a.
theorem envLow {u t : ℝ} (ht : t ≤ 17/20) (hu : 1 ≤ u) :
    1/4+9/4*(31/100)*u-(u-t)^2 ≤ 2*t-t^2 := by
  linarith [mul_nonneg (show 0 ≤ 17/20-t by linarith) (sub_nonneg.mpr hu),
    sq_nonneg (u-959/800)]
theorem envMid {u t : ℝ} (ht : 17/20 ≤ t) :
    2*((2/5)^2+31/100*u)/(49/25)-(u-t)^2/2 ≤ c*t := by
  unfold c
  linarith [sq_nonneg (u-t-31/98)]
theorem envOne {u t : ℝ} (ht : 1 ≤ t) :
    2*((13/20)^2+31/100*u)/(1089/400)-(u-t)^2/2 ≤ 23/100*t+69/200 := by
  linarith [sq_nonneg (u-t-248/1089)]
theorem envTwo {u t : ℝ} (ht : t ≤ 31/10) :
    2*(1+31/100*u)/4-(u-t)^2/2 ≤ 2/15*t+44/75 := by
  linarith [sq_nonneg (u-t-31/200)]
theorem tangent {m v : ℝ} (h : v*(1+m) = 2*m) (x : ℝ) :
    ((2*(x^2+m)-v*(1+x)^2)*(1+m)) = 2*(m-x)^2 := by
  have a := congrArg (fun t : ℝ => (1+x)^2*t) h
  dsimp at a
  linarith
theorem cauchyAux {x y u v : ℝ} :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by linarith [sq_nonneg (x*v-y*u)]

#print axioms rates
#print axioms polytope
#print axioms low
#print axioms lineOne
#print axioms lineTwo
#print axioms lineThree
#print axioms envLow
#print axioms envMid
#print axioms envOne
#print axioms envTwo
#print axioms tangent
#print axioms cauchyAux
end VectorPay

namespace VectorPay
set_option maxHeartbeats 1200000

-- Low cover reallocation. W is p_x+p_y-m^2 and l is the outside coefficient.
theorem reallocate {q a m v e l W J : ℝ}
    (he : 0 ≤ e) (hv : v = q-c*a^3-e) (hl : 2/3 ≤ l)
    (h : v ≤ m*q-c*a^3+l*W) (hj : l*J=(1-m)*q) :
    J ≤ W+3*e/2 := by
  apply le_of_mul_le_mul_left _ (show 0 < l by linarith)
  linarith [mul_le_mul_of_nonneg_right hl he]

theorem meanCost {p q v a e r G d h : ℝ}
    (hv : v=q-c*a^3-e) (hr : r=q-3*e/4)
    (hg : G ≤ d-h+p-r+c*a^3) :
    h+v+G-d-p ≤ -e/4 := by linarith

-- cost addition from two squared means (after scaling)
theorem vectorSquare {x y r a : ℝ} (ha : 0 < a)
    (h : x^2+y^2 ≤ 4*c*a*r) : x ≤ r+c*a := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*c*a by unfold c; positivity)
  linarith [sq_nonneg y,sq_nonneg (x-2*c*a)]

theorem cubicDiff {a : ℝ} (ha : 31/100 ≤ a) :
    (31/100 : ℝ)^3+(a^2-(31/100)^2)^2 ≤ a^3 ∨ 1 < a := by
  by_cases ht : 1 < a
  · exact Or.inr ht
  left
  -- Use a^3-b^3 ≥ a*(a^2-b^2) ≥ (a^2-b^2)^2.
  have u := mul_nonneg (show 0 ≤ a^2-(31/100)^2 by nlinarith)
    (show 0 ≤ a-(a^2-(31/100)^2) by nlinarith)
  linarith

theorem largeCost {a t G p h v : ℝ}
    (ha : 31/100 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hh : h ≤ t^2-c*t^3) (hv : v ≤ a^2-c*a^3)
    (hg : G ≤ (1/2+a^2)*t^2+p-a^2) :
    h+v+G-t^2-p ≤ 3/5*t^2-c*(31/100)^3 := by
  have k := (cubicDiff ha).resolve_right (not_lt.mpr ha')
  unfold c at *
  linarith [sq_nonneg (a^2-(31/100)^2-t^2),
    mul_nonneg (show 0 ≤ t^3 by positivity) (sub_nonneg.mpr ht'),
    show 0 ≤ t^3 by positivity, sq_nonneg t, sq_nonneg (a^2-(31/100)^2)]

theorem margin {u : ℝ} (hu : 0 ≤ u) :
    3/5*u^2-14/5*c*u^3-c*(31/100)^3 ≤ -1/250 := by
  unfold c
  linarith [mul_nonneg (sq_nonneg (u-40/161)) (show 0 ≤ u+20/161 by linarith)]

theorem combine {Y M X E I d R Q u : ℝ} (hu : 0 ≤ u)
    (mix : Y ≤ E-Q+X-c*u^3)
    (high : X ≤ 3/5*d-c*(31/100)^3)
    (row : M ≤ I+u^2-3*c*u^3-d-2*R) :
    Y ≤ E-Q+3/5*(I-M)-6/5*R-1/250 := by
  linarith [margin hu]

theorem exclusion {Y M X d R Q u e : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ R)
    (hq : 0 ≤ Q) (he : 0 ≤ e) (hm : Y ≤ M)
    (mix : Y ≤ 0-Q+X-c*u^3)
    (cases : X ≤ -e/4 ∨ X ≤ 3/5*d-c*(31/100)^3)
    (row : M ≤ 0+u^2-3*c*u^3-d-2*R) : Y ≤ 0 := by
  rcases cases with w|w
  · linarith [show 0 ≤ c*u^3 by unfold c; positivity]
  · linarith [combine hu mix w row]

#print axioms reallocate
#print axioms meanCost
#print axioms vectorSquare
#print axioms cubicDiff
#print axioms largeCost
#print axioms margin
#print axioms combine
#print axioms exclusion
end VectorPay

namespace VectorPay
set_option maxHeartbeats 1200000
theorem stability {Y M E I d p R Q u X e δ : ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ R) (hq : 0 ≤ Q) (he : 0 ≤ e)
    (hy : 0 ≤ Y) (hm : 0 ≤ M) (hi : I ≤ 2*E) (hs : E ≤ 1/600)
    (mix : Y ≤ E-Q+X-c*u^3)
    (cases : X ≤ -e/4 ∨ X ≤ 3/5*d-c*(31/100)^3)
    (row : M ≤ I+u^2-3*c*u^3-d-2*R)
    (rowA : p ≤ 3*d+2*R+E)
    (edit : 9*δ=2*(d+p+u^2+2*R)+Y) :
    Y + Q + c*u^3 + e/4 ≤ E ∧ 9*δ ≤ 10*u^2 + 19*E := by
  have hn : 0 ≤ c*u^3 := by unfold c; positivity
  rcases cases with w|w
  · constructor <;> linarith
  · linarith [combine hu mix w row]
#print axioms stability
end VectorPay
