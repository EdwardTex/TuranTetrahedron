import Transfer

/-! A centered proposal for linear tests and a change of the sign probabilities
for quadratic tests. Scalar version using the conditional cubic. -/
noncomputable section
namespace Tide.Center
set_option maxHeartbeats 2000000

lemma skew (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : (4*x*(1-x))^2*(3*x-1+x*(1-x)) ≤ 1 := by
  by_cases cut : x ≤ 5/8
  · have ha : 0 ≤ x := by linarith
    have hb : 0 ≤ (5/8-x) := by linarith
    have h : 0 ≤ (262144/15625)*x^0*(5/8-x)^6 + (1572864/15625)*x^1*(5/8-x)^5 + (1114112/3125)*x^2*(5/8-x)^4 + (1130496/3125)*x^3*(5/8-x)^3 + (346112/3125)*x^4*(5/8-x)^2 + (94464/15625)*x^5*(5/8-x)^1 + (6544/15625)*x^6*(5/8-x)^0 := by positivity
    linarith only [h]
  · have ha : 0 ≤ (x-5/8) := by linarith
    have hb : 0 ≤ (1-x) := by linarith
    have h : 0 ≤ (6544/729)*(x-5/8)^0*(1-x)^6 + (2048/243)*(x-5/8)^1*(1-x)^5 + (140288/243)*(x-5/8)^2*(1-x)^4 + (1851392/729)*(x-5/8)^3*(1-x)^3 + (917504/243)*(x-5/8)^4*(1-x)^2 + (524288/243)*(x-5/8)^5*(1-x)^1 + (262144/729)*(x-5/8)^6*(1-x)^0 := by positivity
    linarith only [h]

lemma edge (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : 8*x*(1-x)^3 ≤ 1 := by
  by_cases cut : x ≤ 1/2
  · have ha : 0 ≤ x := by linarith
    have hb : 0 ≤ (1/2-x) := by linarith
    have h : 0 ≤ (16)*x^0*(1/2-x)^4 + (16)*x^3*(1/2-x)^1 + (8)*x^4*(1/2-x)^0 := by positivity
    linarith only [h]
  · have ha : 0 ≤ (x-1/2) := by linarith
    have hb : 0 ≤ (1-x) := by linarith
    have h : 0 ≤ (8)*(x-1/2)^0*(1-x)^4 + (48)*(x-1/2)^1*(1-x)^3 + (96)*(x-1/2)^2*(1-x)^2 + (64)*(x-1/2)^3*(1-x)^1 + (16)*(x-1/2)^4*(1-x)^0 := by positivity
    linarith only [h]

lemma bias (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1) : (1-x^2)*(1+3*x) ≤ 2 := by
  by_cases cut : x ≤ 1/2
  · have ha : 0 ≤ x := by linarith
    have hb : 0 ≤ (1/2-x) := by linarith
    have h : 0 ≤ (8)*x^0*(1/2-x)^3 + (12)*x^1*(1/2-x)^2 + (2)*x^2*(1/2-x)^1 + (1)*x^3*(1/2-x)^0 := by positivity
    linarith only [h]
  · have ha : 0 ≤ (x-1/2) := by linarith
    have hb : 0 ≤ (1-x) := by linarith
    have h : 0 ≤ (1)*(x-1/2)^0*(1-x)^3 + (4)*(x-1/2)^1*(1-x)^2 + (16)*(x-1/2)^2*(1-x)^1 + (16)*(x-1/2)^3*(1-x)^0 := by positivity
    linarith only [h]

def mass (m : ℝ) := 2*m*(1-m)
def curve (a b c d m : ℝ) :=
  a*(1-m)^3 + 3*b*m*(1-m)^2 + 3*c*m^2*(1-m) + d*m^3
def diff (a b c d m : ℝ) :=
  mass m * ((1-m)^2*(b-a)+2*m*(1-m)*(c-b)+m^2*(d-c))
def second (a b c d r : ℝ) :=
  (1-r)*a+(3*r-2)*b+(1-3*r)*c+r*d

lemma central (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) : 16*m^2*(1-m)^2 ≤ 1 := by
  have h := mul_nonneg hm (sub_nonneg.mpr hm')
  linarith only [mul_nonneg (sq_nonneg (2*m-1)) (show 0 ≤ 1+4*m*(1-m) by linarith)]

lemma atMost (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) : diff a b c d m ≤ 1/4 := by
  have hn : 0 ≤ 1-m := by linarith
  have ht : 0 ≤ mass m := by unfold mass; positivity
  have h0 := mul_nonneg (sq_nonneg (1-m)) ha
  have h3 := mul_le_mul_of_nonneg_left hd' (sq_nonneg m)
  unfold diff
  by_cases h : m ≤ 1/3
  · have h1 := mul_le_mul_of_nonneg_left hb' (mul_nonneg hn (show 0 ≤ 1-3*m by linarith))
    have h2 := mul_le_mul_of_nonneg_left hc' (mul_nonneg hm (show 0 ≤ 2-3*m by linarith))
    have u : (1-m)^2*(b-a)+2*m*(1-m)*(c-b)+m^2*(d-c) ≤ (1-m)^2 := by
      linarith only [h0,h1,h2,h3]
    refine (mul_le_mul_of_nonneg_left u ht).trans ?_
    unfold mass
    linarith only [edge m hm hm']
  have h1 := mul_nonneg hb (mul_nonneg hn (show 0 ≤ 3*m-1 by linarith))
  by_cases h' : m ≤ 2/3
  · have h2 := mul_le_mul_of_nonneg_left hc' (mul_nonneg hm (show 0 ≤ 2-3*m by linarith))
    have u : (1-m)^2*(b-a)+2*m*(1-m)*(c-b)+m^2*(d-c) ≤ 2*m*(1-m) := by
      linarith only [h0,h1,h2,h3]
    refine (mul_le_mul_of_nonneg_left u ht).trans ?_
    unfold mass
    linarith only [central m hm hm']
  · have h2 := mul_nonneg hc (mul_nonneg hm (show 0 ≤ 3*m-2 by linarith))
    have u : (1-m)^2*(b-a)+2*m*(1-m)*(c-b)+m^2*(d-c) ≤ m^2 := by
      linarith only [h0,h1,h2,h3]
    refine (mul_le_mul_of_nonneg_left u ht).trans ?_
    unfold mass
    linarith only [edge (1-m) hn (by linarith)]

lemma bend (a b c d m s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hb' : b ≤ 1) (hc' : c ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    -1/4 ≤ (mass m)^2 * second a b c d (m+mass m*s/3) := by
  generalize hreq : m+mass m*s/3 = r
  have hn : 0 ≤ 1-m := by linarith
  have ht : 0 ≤ mass m := by unfold mass; positivity
  have hr : m ≤ r := by linarith only [hreq,mul_nonneg ht hs]
  have hu : r ≤ m+m*(1-m)/3 := by
    unfold mass at hreq
    linarith only [hreq,mul_le_mul_of_nonneg_left hs' (mul_nonneg hm hn)]
  have h0 := mul_nonneg (show 0 ≤ 1-r by linarith [sq_nonneg (1-m)]) ha
  have h3 := mul_nonneg (hm.trans hr) hd
  by_cases l : r ≤ 1/3
  · have h1 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2-3*r by linarith)
    have h2 := mul_nonneg (show 0 ≤ 1-3*r by linarith) hc
    have e : 3*m-2 ≤ second a b c d r := by unfold second; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sq_nonneg (mass m)))
    unfold mass
    linarith only [skew (1-m) hn (by linarith),pow_nonneg (mul_nonneg hm hn) 3]
  have h2 := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 3*r-1 by linarith)
  by_cases h : r ≤ 2/3
  · have h1 := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2-3*r by linarith)
    have e : -1 ≤ second a b c d r := by unfold second; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sq_nonneg (mass m)))
    unfold mass
    linarith only [central m hm hm']
  · have h1 := mul_nonneg (show 0 ≤ 3*r-2 by linarith) hb
    have e : 1-3*m-m*(1-m) ≤ second a b c d r := by unfold second; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sq_nonneg (mass m)))
    unfold mass
    linarith only [skew m hm hm']

theorem linearGain (a b c d m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb' : b ≤ 1) (hc' : c ≤ 1) (hd' : d ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (h : 0 ≤ diff a b c d m) :
    3*(diff a b c d m)^2 ≤
    curve a b c d (m+mass m*(2*diff a b c d m)) - curve a b c d m := by
  let s := 2*diff a b c d m
  have e := bend a b c d m s ha hb hc hd hb' hc' hm hm' (by unfold s; linarith)
    (by unfold s; linarith [atMost a b c d m ha hb hc hb' hc' hd' hm hm'])
  have r : curve a b c d (m+mass m*s)-curve a b c d m =
    3*s*diff a b c d m + 3*s^2*((mass m)^2 * second a b c d (m+mass m*s/3)) := by
    unfold curve second mass diff
    unfold mass
    ring
  rw [show 2*diff a b c d m = s from rfl,r]
  have v := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  unfold s at *
  linarith only [v]


lemma clipped (u v : ℝ) (hu : -1 ≤ u) (hh : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    2*e*(u-v) ≤ 1-v*u+(u-v) := by
  by_cases h : v ≤ u
  · linarith only [mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+v by linarith)]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos he (show u-v ≤ 0 by linarith),
      mul_nonneg (show 0 ≤ 1+u by linarith) (sub_nonneg.mpr hv')]

theorem quadraticGain (x t y : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hs : 2*x ≤ 1-t^2) (hp : 3*x ≤ (1+3*t)*y) :
    3*x^2 ≤ y := by
  have h : 0 < 1+3*t := by linarith
  have u : x*(1+3*t) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hs h.le,bias t ht ht']
  apply le_of_mul_le_mul_left _ h
  linarith only [hp,mul_le_mul_of_nonneg_left u hx]

theorem weightedSigns (x m a c gp gn : ℝ) (hx : 0 ≤ x) (hm : m^2 ≤ 1)
    (hs : 2*x ≤ 1-(m^2)^2)
    (plus : 3*a+3*x+c ≤ (1+m)^3*gp) (minus : -3*a+3*x-c ≤ (1-m)^3*gn) :
    3*x^2 ≤ ((1+m)^3*gp+(1-m)^3*gn)/((1+m)^3+(1-m)^3) := by
  apply quadraticGain _ (m^2) _ (sq_nonneg _) hm hx hs
  rw [← mul_div_assoc,le_div_iff₀ (show 0 < (1+m)^3+(1-m)^3 by linarith [sq_nonneg m])]
  linarith only [mul_le_mul_of_nonneg_left plus (show 0 ≤ 1+3*m^2 by positivity),
    mul_le_mul_of_nonneg_left minus (show 0 ≤ 1+3*m^2 by positivity)]

theorem selectorGain (x d g : ℝ) (hx : 0 ≤ x) (hd : d ≤ 1) (hg : 0 ≤ g)
    (step : x ≤ d*g) (range : x ≤ d*(1-d)) :
    3*x^2 ≤ g := by
  have h : x ≤ 1/4 := by linarith only [range,sq_nonneg (d-1/2)]
  linarith only [hx,mul_le_mul_of_nonneg_left h hx,step,mul_le_of_le_one_left hg hd]

theorem average {I : Type} [Fintype I] (p x g : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (target : θ ≤ ∑ i, p i*x i)
    (hg : ∀ i, 0 ≤ g i)
    (step : ∀ i, 0 ≤ x i → 3*(x i)^2 ≤ g i) :
    3*θ^2 ≤ ∑ i, p i*g i := by
  have aux (i : I) : 6*θ*x i-3*θ^2 ≤ g i := by
    by_cases h : 0 ≤ x i
    · linarith only [step i h, sq_nonneg (x i-θ)]
    · linarith only [hg i, sq_nonneg θ,
        mul_nonpos_of_nonneg_of_nonpos hθ (le_of_not_ge h)]
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (aux i) (hp i))
  simp only [mul_sub, mul_left_comm (p _) (6*θ), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, h1] at h
  linarith only [h, mul_le_mul_of_nonneg_left target hθ]

#print axioms skew
#print axioms edge
#print axioms bias
#print axioms central
#print axioms atMost
#print axioms bend
#print axioms linearGain
#print axioms clipped
#print axioms quadraticGain
#print axioms weightedSigns
#print axioms selectorGain
#print axioms average
end Tide.Center
