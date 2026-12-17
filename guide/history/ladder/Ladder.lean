import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Ladder
set_option maxHeartbeats 2400000

-- z is the average probability that another position does not prevent deletion.
lemma saving (b r : ℝ) :
    b^3+3*b^2*r/2+b*r^2+r^3/4 =
    (b+r/2)^3+(b+r/2)*r^2/4 := by ring

lemma meanIdentity (p cross inner : ℝ) :
    p-cross-inner/2 = p-(2*cross+inner)/2 := by ring

lemma tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    z^3+3*z^2*(x-z) ≤ x^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-z)) (show 0 ≤ x+2*z by positivity)]

lemma second (D B A : ℝ) :
    (6*D+24*A+6*B)/36=(D+5*B)/6+2*(A-B)/3 := by ring

-- L includes all variance and independent-set bonuses after multiplying by 28.
lemma sandwich {D B A P z R tau : ℝ} (hc : 6*D+24*A+6*B ≤ 14*tau)
    (hu : tau ≤ 4*(P-P*z^3-R))
    (he : D=2*P*(1-z)) :
    15*B+12*(A-B)+28*R ≤ P*(22+6*z-28*z^3) := by
  linarith only [hc,hu,he]

lemma alphaRange {r : ℝ} (hr : 0 ≤ r) (he : 7*r^2+7*r=2) :
    23/100 ≤ r ∧ r ≤ 233/1000 := by
  constructor
  · by_contra! h
    linarith only [he,mul_nonneg hr (show 0 ≤ 23/100-r by linarith),h]
  · by_contra! h
    linarith only [he,sq_nonneg (r-233/1000),h]

lemma polynomial {r : ℝ} (he : 7*r^2+7*r=2) (z : ℝ) :
    22+6*z-28*z^3 = 30*(1-r)+(6-84*r^2)*(z-r)-28*(z-r)^2*(z+2*r) := by
  linarith only [congrArg (fun u : ℝ => u*(r-1)) he]

lemma rate {r : ℝ} (hr : 0 ≤ r) (he : 7*r^2+7*r=2) :
    1 ≤ 6-84*r^2 ∧ 6-84*r^2 ≤ 2 := by
  obtain ⟨h1,h2⟩ := alphaRange hr he
  constructor <;> linarith

lemma constant {r : ℝ} (he : 7*r^2+7*r=2) :
    2*(1-r)*(28+14*r)/48=1 := by linarith

lemma main {D B A P z r R : ℝ}
    (he : 7*r^2+7*r=2) (_hr : 0 ≤ r)
    (hd : D=2*P*(1-z))
    (h : 15*B+12*(A-B)+28*R ≤ P*(22+6*z-28*z^3)) :
    (30+(6-84*r^2))*(1-r)*(P-((28+14*r)/48)*B) ≥
      (6-84*r^2)/2*(D-B)+12*(A-B)+28*R+28*P*(z-r)^2*(z+2*r) := by
  have c := congrArg (fun u : ℝ => u*((30+(6-84*r^2))*B/2)) (constant he)
  have d := congrArg (fun u : ℝ => u*((6-84*r^2)/2)) hd
  have t := congrArg (fun u : ℝ => P*u) (polynomial he z)
  dsimp at c d t
  linarith only [h,c,d,t]

lemma bound {D B A P z r R : ℝ}
    (he : 7*r^2+7*r=2) (hr : 0 ≤ r) (hd : D=2*P*(1-z))
    (h : 15*B+12*(A-B)+28*R ≤ P*(22+6*z-28*z^3))
    (hp : 0 ≤ P) (hz : 0 ≤ z) (hR : 0 ≤ R) (hD : B ≤ D) (hA : B ≤ A) :
    ((28+14*r)/48)*B ≤ P := by
  have h1 := main he hr hd h
  obtain ⟨l,u⟩ := rate hr he
  have h2 : 0 < (30+(6-84*r^2))*(1-r) :=
    mul_pos (by linarith) (by linarith [(alphaRange hr he).2])
  by_contra! h0
  linarith only [mul_neg_of_pos_of_neg h2 (sub_neg.mpr h0),h1,hR,hA,
    mul_nonneg (show 0 ≤ 6-84*r^2 by linarith) (sub_nonneg.mpr hD),
    show 0 ≤ P*(z-r)^2*(z+2*r) by positivity]

#print axioms saving
#print axioms meanIdentity
#print axioms tangent
#print axioms second
#print axioms sandwich
#print axioms alphaRange
#print axioms polynomial
#print axioms rate
#print axioms constant
#print axioms main
#print axioms bound
end Ladder
