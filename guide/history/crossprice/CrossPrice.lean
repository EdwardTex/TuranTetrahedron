import Beacon

namespace CrossPrice
open Sharp Canopy Finset
noncomputable section
set_option maxHeartbeats 1800000

-- For a fixed ordered ik, wedge and triangle contributions use disjoint j.
lemma row {s t v r w b c : ℝ} (hs : 0 < s) (ht : t ≤ s) (hv : 0 ≤ v)
    (hr : r+w ≤ t) (hb : s*b ≤ v*r) (hc : s*c ≤ v*w) :
    b+c ≤ v := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [hb,hc,mul_le_mul_of_nonneg_left (hr.trans ht) hv]

-- The squared loss on ik pays for its own two contact orientations.
lemma edgeLoss {m v s p : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hp : (m+v)^2 ≤ p) :
    3/4*(s-min m s)^2 + 2*s*m + s*v ≤ s^2 + p := by
  have b := Beacon.pairSquare hp (rfl : min m s = min m s)
  linarith only [b,sq_nonneg (2*v-(s-min m s)),
    mul_nonneg hv (show 0 ≤ 2*m-min m s by linarith [min_le_left m s])]

variable {E K : Type} [DecidableEq E]

lemma rescale (S : Finset E) (q z : E → ℝ) (y : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hz : ∀ i ∈ S, 0 ≤ z i) (hy : 0 ≤ y) :
    y*(∑ i ∈ S,q i*z i) ≤ energy S q z/4 +
      3/8*(∑ i ∈ S,q i*z i^2) + 4*y^3/9 := by
  let k := fun i => (3:ℝ)/4*z i
  have hk (i) (hi : i ∈ S) : 0 ≤ k i := mul_nonneg (by norm_num) (hz i hi)
  have e : energy S q k = 3/4*energy S q z := by
    unfold energy
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold k
    rw [← mul_min_of_nonneg _ _ (show (0:ℝ) ≤ 3/4 by norm_num)]
    ring
  have w : (∑ i ∈ S,q i*k i) = 3/4*(∑ i ∈ S,q i*z i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold k; ring
  have l : (∑ i ∈ S,q i*(max (k i-0) 0)^2) = 9/16*(∑ i ∈ S,q i*z i^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [sub_zero,max_eq_left (hk i hi)]
    unfold k
    ring
  have a := mainEstimate S q k 0 y
    (3/16*energy S q z + 9/32*(∑ i ∈ S,q i*z i^2)) le_rfl hq hk
    (by rw [l,e]; linarith)
  rw [w,budget,max_eq_left hy] at a
  linarith only [a]

theorem aggregate (S : Finset E) (T : Finset K) (q : E → ℝ)
    (w f g : K → ℝ) (z : E → ℝ) (y J D : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hz : ∀ i ∈ S, 0 ≤ z i) (hy : 0 ≤ y)
    (mass : D = (∑ i ∈ S,q i*z i) + 2*(∑ x ∈ T,w x*(f x+g x)))
    (pay : energy S q z/4 + 3/8*(∑ i ∈ S,q i*z i^2) +
        (∑ x ∈ T,w x*(f x+g x)^2) ≤ J) :
    y*D - J + (∑ x ∈ T,w x*(f x+g x-y)^2) ≤
      (∑ x ∈ T,w x)*y^2 + 4*y^3/9 := by
  have r : (∑ x ∈ T,w x*(f x+g x-y)^2) =
      (∑ x ∈ T,w x*(f x+g x)^2) -
      2*y*(∑ x ∈ T,w x*(f x+g x)) + (∑ x ∈ T,w x)*y^2 := by
    rw [mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [r,mass]
  linarith only [pay,rescale S q z y hq hz hy]

lemma saving {t a x d h : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : x = a-t) (hst : t ≤ a)
    (hh : h ≤ 2/9) (hc : h ≤ d-d^2/3) :
    a^3*h-t*a^2*d + 4*x^3/9 + t*x^2/8 ≤ a*x^2-x^3/3 := by
  have h0 : 0 ≤ x := by linarith
  have ht' : t = a-x := by linarith
  rw [ht']
  rcases le_total x (a/6) with k|k
  · linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg ha 3),
      mul_nonneg ha (sq_nonneg (a*d-3*x/2)),
      mul_le_mul_of_nonneg_right k (sq_nonneg x),pow_nonneg h0 3]
  have z : a*h-(a-x)*d ≤ 2*a/9-(a-x)*(29/120) := by
    rcases le_total (29/120) d with u|u
    · linarith only [mul_le_mul_of_nonneg_left hh ha,
        mul_le_mul_of_nonneg_left u (show 0 ≤ a-x by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hc ha,
      mul_nonneg ha (sq_nonneg (d-29/120)),
      mul_nonneg (show 0 ≤ x-29/180*a by linarith) (sub_nonneg.mpr u),ha]
  have w : 0 ≤ (a-x)*(47/72*x^2-2/9*a*x+7/360*a^2) := by
    apply mul_nonneg (by linarith)
    linarith only [sq_nonneg (47*x-8*a),sq_nonneg a]
  linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg a),w]

def diff (t a : ℝ) := 4*(max (a-t) 0)^3/9 + t*(max (a-t) 0)^2/8 -
    (max (t-a) 0)^3/9

lemma transfer {t a D J h d : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hh : h ≤ 2/9) (hc : h ≤ d-d^2/3)
    (hy : a < t → (t-a)*D - J ≤ a*(t-a)^2 + 4*(t-a)^3/9) :
    (t-a)*(a^2+D)-J + a^3*h-t*a^2*d + diff t a ≤ (t^3-a^3)/3 := by
  unfold diff
  by_cases g : a < t
  · rw [max_eq_right (by linarith : a-t ≤ 0),max_eq_left (by linarith : 0 ≤ t-a)]
    linarith only [hy g,mul_le_mul_of_nonneg_left (show h ≤ d by linarith [sq_nonneg d])
      (pow_nonneg ha 3),mul_le_mul_of_nonneg_right g.le (mul_nonneg (sq_nonneg a) hd)]
  rw [max_eq_left (by linarith : 0 ≤ a-t),max_eq_right (by linarith : t-a ≤ 0)]
  linarith only [saving ha ht rfl (le_of_not_gt g) hh hc, hJ,
    mul_nonneg (sub_nonneg.mpr (le_of_not_gt g)) hD]

def net (t a : ℝ) := diff t a - a*(max (a-t) 0)^2/32
lemma up {a b : ℝ} (h : a ≤ b) :
    net a b = 4*(b-a)^3/9+a*(b-a)^2/8-b*(b-a)^2/32 := by
  unfold net diff
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring
lemma down {a b : ℝ} (h : a ≤ b) : net b a = -(b-a)^3/9 := by
  unfold net diff
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

lemma ordered {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ net a b + net b c + net c a ∧ 0 ≤ net a c + net c b + net b a := by
  rw [up hab,up hbc,down (hab.trans hbc),up (hab.trans hbc),down hbc,down hab]
  have hp := sub_nonneg.mpr hab
  have hq := sub_nonneg.mpr hbc
  have hr := sub_nonneg.mpr (hab.trans hbc)
  constructor
  · linarith only [mul_nonneg ha (sq_nonneg (b-a)),mul_nonneg ha (sq_nonneg (c-b)),
      mul_nonneg hr (sq_nonneg ((b-a)-(c-b))),
      mul_nonneg hp (sq_nonneg ((b-a)-(c-b))),pow_nonneg hq 3]
  · linarith only [mul_nonneg ha (sq_nonneg (c-a)),pow_nonneg hp 3,pow_nonneg hq 3,
      mul_nonneg (mul_nonneg hp hq) hr]

lemma cycle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ net a b + net b c + net c a := by
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact (ordered ha ab bc).1
    rcases le_total a c with ac|ca
    · linarith only [(ordered ha ac cb).2]
    linarith only [(ordered hc ca ab).1]
  rcases le_total a c with ac|ca
  · linarith only [(ordered hb ba ac).2]
  rcases le_total b c with bc|cb
  · linarith only [(ordered hb bc ca).1]
  linarith only [(ordered hc cb ba).2]

theorem three {a b c A B C L R P Q T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : A-P+diff c a ≤ (c^3-a^3)/3)
    (j : B-Q+diff a b ≤ (a^3-b^3)/3)
    (k : C-T+diff b c ≤ (b^3-c^3)/3) (eq : A+B+C = 9*L-5+2*R) :
    9*L-5+2*R+(a*(max (a-c) 0)^2+b*(max (b-a) 0)^2+c*(max (c-b) 0)^2)/32
      ≤ P+Q+T := by
  have g := cycle ha hb hc
  unfold net at g
  linarith only [g,i,j,k,eq]

#print axioms row
#print axioms edgeLoss
#print axioms rescale
#print axioms aggregate
#print axioms saving
#print axioms transfer
#print axioms ordered
#print axioms cycle
#print axioms three
end
end CrossPrice

namespace CrossPrice
noncomputable section
set_option maxHeartbeats 1600000

lemma pairMass {a D J : ℝ} (hD : 0 ≤ D) (hu : D ≤ 1-a^2)
    (pay : ∀ y : ℝ, 0 ≤ y → y*D-J ≤ a*y^2+4*y^3/9) :
    D^2 ≤ 4*J := by
  have ha : 0 ≤ 1-a := by nlinarith [sq_nonneg (a-1)]
  have l : 9*a + 2*D ≤ 9 := by linarith [sq_nonneg (a-1)]
  linarith only [pay (D/2) (by positivity),mul_le_mul_of_nonneg_right l (sq_nonneg D)]

def rise (t a : ℝ) := a*(max (a-t) 0)^2
def coarse (t a : ℝ) := 4*rise t a-rise a t
lemma oriented {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    0 ≤ coarse a b + coarse b c + coarse c a ∧
    0 ≤ coarse a c + coarse c b + coarse b a := by
  unfold coarse rise
  simp only [max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr hbc),
    max_eq_left (sub_nonneg.mpr (hab.trans hbc)),max_eq_right (sub_nonpos.mpr hab),
    max_eq_right (sub_nonpos.mpr hbc),max_eq_right (sub_nonpos.mpr (hab.trans hbc))]
  have hp := sub_nonneg.mpr hab
  have hq := sub_nonneg.mpr hbc
  have hr := sub_nonneg.mpr (hab.trans hbc)
  constructor
  · linarith only [mul_nonneg ha (sq_nonneg ((b-a)-(c-b))),
      mul_nonneg ha (sq_nonneg (b-a)),mul_nonneg ha (sq_nonneg (c-b)),
      mul_nonneg (show 0 ≤ (c-b)+2*(b-a) by linarith) (sq_nonneg ((b-a)-(c-b))),
      pow_nonneg hq 3,pow_nonneg hp 3,mul_nonneg hp (sq_nonneg (c-b))]
  · have hc := ha.trans (hab.trans hbc)
    linarith only [mul_nonneg hc (sq_nonneg (c-a)),mul_nonneg (mul_nonneg hp hq) hc,
      mul_nonneg hq (sq_nonneg (b-a))]
lemma riseCycle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ coarse a b + coarse b c + coarse c a := by
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact (oriented ha ab bc).1
    rcases le_total a c with ac|ca
    · linarith only [(oriented ha ac cb).2]
    linarith only [(oriented hc ca ab).1]
  rcases le_total a c with ac|ca
  · linarith only [(oriented hb ba ac).2]
  rcases le_total b c with bc|cb
  · linarith only [(oriented hb bc ca).1]
  linarith only [(oriented hc cb ba).2]

lemma rough {a t D J h d : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hd : 0 ≤ d) (hc : h ≤ d-d^2/3)
    (pay : ∀ y : ℝ, 0 ≤ y → y*D-J ≤ a*y^2+4*y^3/9) :
    (t-a)*(a^2+D)-J+a^3*h-t*a^2*d + J/2+a^3*d^2/6 ≤
    (t^3-a^3)/3+rise t a+3/2*rise a t := by
  unfold rise
  have z := mul_le_mul_of_nonneg_left hc (pow_nonneg ha 3)
  rcases le_total a t with u|u
  · rw [max_eq_left (sub_nonneg.mpr u),max_eq_right (sub_nonpos.mpr u)]
    linarith only [z,pay (2*(t-a)) (by linarith),
      mul_nonneg (sub_nonneg.mpr u) (mul_nonneg (sq_nonneg a) hd),
      mul_nonneg ha (sq_nonneg (t-a)),pow_nonneg (sub_nonneg.mpr u) 3,
      mul_nonneg (pow_nonneg ha 3) (sq_nonneg d)]
  rw [max_eq_left (sub_nonneg.mpr u),max_eq_right (sub_nonpos.mpr u)]
  linarith only [hJ,z,mul_nonneg (sub_nonneg.mpr u) hD,
    mul_nonneg ha (sq_nonneg (a*d-3*(a-t))),mul_nonneg ha (sq_nonneg (a-t)),
    mul_nonneg ht (sq_nonneg (a-t))]

lemma edit {a J d D d₀ δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hj : 0 ≤ J) (hj' : J ≤ 1) (hd : D^2 ≤ 4*J)
    (hδ : 0 ≤ δ) (he : δ ≤ 2*D+J+d₀+a^3*d) :
    δ^2 ≤ 136*(J/2+a^3*d^2/6+225*d₀^2/600) := by
  have p := pow_nonneg ha 3
  have u : a^3 ≤ 1 := by simpa using pow_le_pow_left₀ ha ha' 3
  have h := pow_le_pow_left₀ hδ he 2
  linarith only [h,hd,mul_nonneg p (sq_nonneg d),
    mul_nonneg (mul_nonneg p (sub_nonneg.mpr u)) (sq_nonneg d),
    mul_nonneg hj (sub_nonneg.mpr hj'),sq_nonneg d₀,
    sq_nonneg (2*D-J),sq_nonneg (d₀-a^3*d),sq_nonneg (2*D+J-d₀-a^3*d)]

theorem stability {G S T U V W : ℝ} (fine : S/32+U/600 ≤ G)
    (coarseBound : V+U/600 ≤ G+S+3/2*T) (ratio : T ≤ 4*S)
    (dist : W ≤ 136*(V+225*U/600)) : W ≤ 30600*G := by
  linarith only [fine,coarseBound,ratio,dist]

#print axioms pairMass
#print axioms oriented
#print axioms riseCycle
#print axioms rough
#print axioms edit
#print axioms stability
end
end CrossPrice
