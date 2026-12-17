import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Tariff
noncomputable section
open Finset
set_option maxHeartbeats 2200000

def lin (x t : ℝ) := x*t-t^2/2
def cube (x t : ℝ) := (x^3-(x-t)^3)/3
def cut (x t : ℝ) := min (max (x-1/2) 0) t
def bill (x t : ℝ) := cube x t - cube (x-1/2) (cut x t)

lemma fall {x u v w : ℝ} (huv : u ≤ v) :
    w*(lin x v-lin x u) ≤ (v-u)*w^2/4 + cube x v - cube x u := by
  unfold lin cube
  have h := sub_nonneg.mpr huv
  linarith only [mul_nonneg h (sq_nonneg (2*x-u-v-w)), show 0 ≤ (v-u)^3 by positivity]

lemma clipped {x u v w : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hw : w ≤ 1) :
    w*(lin x v-lin x u) ≤ (v-u)*w^2/4 + bill x v - bill x u := by
  have aux (a b : ℝ) (hab : a ≤ b) (hb : b ≤ x-1/2) :
      w*(lin x b-lin x a) ≤ (b-a)*w^2/4+cube x b-cube x a-
        (cube (x-1/2) b-cube (x-1/2) a) := by
    unfold lin cube
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab)
       (sub_nonneg.mpr hw)) (show 0 ≤ 4*x-2*a-2*b-1-w by linarith)]
  unfold bill cut
  rcases le_total (x-1/2) u with h₁|h₁
  · rw [min_eq_left (max_le h₁ hu),min_eq_left (max_le (h₁.trans h) (hu.trans h))]
    linarith only [fall (x:=x) (w:=w) h]
  rw [max_eq_left (hu.trans h₁),min_eq_right h₁]
  rcases le_total (x-1/2) v with h₂|h₂
  · rw [min_eq_left h₂]
    linarith only [aux u _ h₁ le_rfl, fall (x:=x) (w:=w) h₂]
  rw [min_eq_right h₂]
  linarith only [aux u v h h₂]

structure Plan where
  x : ℝ
  b : ℝ
  r : ℝ
  hr : 0 ≤ r
  hx : r ≤ x
  hb : x ≤ b
  hhalf : r ≤ 1/2

namespace Plan
variable (p : Plan)
def u (t : ℝ) := min t (p.x-p.r)
def v (t : ℝ) := min t (p.b-p.r) - p.u t
def z (t : ℝ) := min t p.b - min t (p.b-p.r)
def fee (t : ℝ) := lin p.x (p.u t) + p.r*p.v t + lin p.r (p.z t)
def spent (t : ℝ) := bill p.x (p.u t) + p.r^2*p.v t + cube p.r (p.z t)
def cost := p.x^3/3 + (p.b-p.x)*p.r^2 - (max (p.x-1/2) 0)^3/3

lemma band {a b t s : ℝ} (hab : a ≤ b) (ht : t ≤ s) :
    min t b-min t a ≤ min s b-min s a := by
  rcases le_total t a with ha|ha
  · rw [min_eq_left ha,min_eq_left (ha.trans hab),sub_self]
    exact sub_nonneg.mpr (min_le_min le_rfl hab)
  rw [min_eq_right ha,min_eq_right (ha.trans ht)]
  exact sub_le_sub (min_le_min ht le_rfl) le_rfl

theorem step {t s w : ℝ} (ht : 0 ≤ t) (h : t ≤ s) (_hw : 0 ≤ w) (hw' : w ≤ 1) :
    w*(p.fee s-p.fee t) ≤ (s-t)*w^2/4 + p.spent s - p.spent t := by
  have hr := p.hr
  have hx := p.hx
  have hb := p.hb
  have hu : p.u t ≤ p.u s := min_le_min h le_rfl
  have hv : p.v t ≤ p.v s := band (by linarith : p.x-p.r ≤ p.b-p.r) h
  have hz : p.z t ≤ p.z s := band (by linarith : p.b-p.r ≤ p.b) h
  have hn : 0 ≤ p.u t := le_min ht (sub_nonneg.mpr hx)
  have hl := clipped (x:=p.x) hn hu hw'
  have hf := fall (x:=p.r) (w:=w) hz
  have hp : p.u s + p.v s + p.z s - (p.u t+p.v t+p.z t) ≤ s-t := by
    simp only [v,z]
    rcases le_total s p.b with hs|hs
    · rw [min_eq_left hs,min_eq_left (h.trans hs)]; linarith
    rw [min_eq_right hs]
    rcases le_total t p.b with h₁|h₁
    · rw [min_eq_left h₁]; linarith
    rw [min_eq_right h₁]; linarith
  change w*(lin p.x (p.u s)-lin p.x (p.u t)) ≤ _ at hl
  unfold fee spent
  linarith only [hl,hf,mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (2*p.r-w)),
    mul_le_mul_of_nonneg_right hp (sq_nonneg w)]

theorem endCost : p.spent p.b = p.cost := by
  have hr := p.hr
  have hx := p.hx
  have hb := p.hb
  have hh := p.hhalf
  unfold spent bill cut cost z v u
  rw [min_eq_right (show p.x-p.r ≤ p.b by linarith),
      min_eq_right (show p.b-p.r ≤ p.b by linarith),min_self,
      min_eq_left (show max (p.x-1/2) 0 ≤ p.x-p.r by exact max_le (by linarith) (by linarith))]
  unfold cube
  rcases le_total p.x (1/2) with h|h
  · rw [max_eq_right (by linarith : p.x-1/2 ≤ 0)]; ring
  rw [max_eq_left (by linarith : 0 ≤ p.x-1/2)]; ring
theorem maxCost {t : ℝ} (ht : 0 ≤ t) : p.spent t ≤ p.cost := by
  have hr := p.hr
  have hb := p.hb
  rcases le_total t p.b with h|h
  · linarith [p.step ht h (le_refl (0:ℝ)) (by norm_num),p.endCost]
  rw [← p.endCost]
  unfold spent z v u
  simp only [min_eq_right h,min_self,min_eq_right (show p.b-p.r ≤ t by linarith),
    min_eq_right (show p.x-p.r ≤ t by linarith),min_eq_right (show p.b-p.r ≤ p.b by linarith),
    min_eq_right (show p.x-p.r ≤ p.b by linarith),le_refl]

theorem transfer {t m U : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ U)
    (h1 : p.x ≤ m → m^2-p.x^2-2*p.r*(m-p.x) ≤ U)
    (h2 : m^2-p.x^2-2*p.r*(p.b-p.x) ≤ U) :
    t*m ≤ t^2/2 + U/2 + p.fee t := by
  have hr := p.hr
  have hb := p.hb
  have hx := p.hx
  have hu' (h : m ≤ p.x) : t*m ≤ t*p.x := mul_le_mul_of_nonneg_left h ht
  unfold fee z v u lin
  rcases le_total t (p.x-p.r) with h|h
  · rw [min_eq_left h,min_eq_left (by linarith : t ≤ p.b-p.r),min_eq_left (by linarith : t ≤ p.b)]
    rcases le_total m p.x with hm|hm
    · linarith only [hu' hm,hu]
    linarith only [h1 hm, sq_nonneg (m-p.x),mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h)]
  rw [min_eq_right h]
  rcases le_total t (p.b-p.r) with g|g
  · rw [min_eq_left g,min_eq_left (by linarith : t ≤ p.b)]
    rcases le_total m p.x with hm|hm
    · linarith only [hu' hm,hu,sq_nonneg (t-p.x+p.r)]
    linarith only [h1 hm,sq_nonneg (t-m+p.r)]
  rw [min_eq_right g]
  rcases le_total t p.b with k|k
  · rw [min_eq_left k]
    rcases le_total m p.x with hm|hm
    · linarith only [hu' hm,hu,mul_nonneg (sub_nonneg.mpr hb)
         (show 0 ≤ 2*t+2*p.r-p.b-p.x by linarith)]
    rcases le_total m p.b with hl|hl
    · linarith only [h1 hm,mul_nonneg (sub_nonneg.mpr hl)
         (show 0 ≤ 2*t+2*p.r-p.b-m by linarith)]
    linarith only [h2,mul_nonneg (sub_nonneg.mpr hl)
       (show 0 ≤ m+p.b-2*t by linarith)]
  rw [min_eq_right k]
  linarith only [h2,sq_nonneg (m-t)]

variable {ι : Type} [DecidableEq ι]
def energy (S : Finset ι) (a s : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, a i*a j*(min (s i) (s j)-t)

theorem finite (S : Finset ι) (a s : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hs : ∀ i ∈ S, t ≤ s i)
    (hw : ∑ i ∈ S, a i ≤ 1) :
    (∑ i ∈ S, a i*(p.fee (s i)-p.fee t)) ≤
      energy S a s t/4 + p.cost-p.spent t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp only [energy,sum_empty]; linarith [p.maxCost ht]
    obtain ⟨i,hi,hl⟩ := S.exists_min_image s hn
    let R := S.erase i
    have hm := hs i hi
    have hw' : ∑ j ∈ R,a j ≤ 1 := le_trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j hj _ => ha j hj)) hw
    have hI := ih R (erase_ssubset hi) (ht.trans hm)
      (fun j hj => ha j (mem_of_mem_erase hj))
      (fun j hj => hl j (mem_of_mem_erase hj)) hw'
    have hf : (∑ j ∈ S,a j*(p.fee (s j)-p.fee t)) =
        (∑ j ∈ R,a j*(p.fee (s j)-p.fee (s i))) +
        (∑ j ∈ S,a j)*(p.fee (s i)-p.fee t) := by
      have eq : (∑ j ∈ R,a j*(p.fee (s j)-p.fee (s i))) =
          ∑ j ∈ S,a j*(p.fee (s j)-p.fee (s i)) := by apply sum_erase; simp
      rw [eq,sum_mul,← sum_add_distrib]
      exact sum_congr rfl (fun j _ => by ring)
    have he : energy S a s (s i) = energy R a s (s i) := by
      unfold energy
      rw [←sum_erase (s:=S) (a:=i) (by
        apply sum_eq_zero
        intro j hj
        simp [min_eq_left (hl j hj)])]
      apply sum_congr rfl
      intro j hj
      symm
      apply sum_erase
      simp [min_eq_right (hl j (mem_of_mem_erase hj))]
    have he' : energy S a s t = energy R a s (s i) + (s i-t)*(∑ j ∈ S,a j)^2 := by
      rw [← he,sq,sum_mul,mul_sum]
      unfold energy
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    rw [hf,he']
    linarith only [hI,p.step ht hm (sum_nonneg ha) hw]
end Plan
end
end Tariff
#print axioms Tariff.Plan.finite
#print axioms Tariff.Plan.transfer
namespace Tariff
set_option maxHeartbeats 2200000
noncomputable section
def L (m : ℝ) := max (1-m) ((1+m)/2)

theorem slope {x m b : ℝ} (hx : 0 ≤ x) (h : x ≤ m) (hm : m ≤ b) (hb : b ≤ 1) :
    (b^2+b*x+x^2)*L m ≤ (b^2+b*m+m^2)*L x := by
  have hp := hx.trans h
  have hbp := hp.trans hm
  have hl : 0 ≤ L x := le_trans (by positivity) (le_max_right _ _)
  have he : L m * (1+x) ≤ L x * (1+m) := by
    unfold L
    rw [max_mul_of_nonneg _ _ (show 0 ≤ 1+x by positivity)]
    apply max_le
    · linarith only [h,mul_le_mul_of_nonneg_right (le_max_left (1-x) ((1+x)/2))
        (show 0 ≤ 1+m by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (le_max_right (1-x) ((1+x)/2))
        (show 0 ≤ 1+m by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+x by positivity)
  have es : 0 ≤ (m-x)*(b*(1-b)+m+x+x*m)*L x :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h)
      (by have := sub_nonneg.mpr hb; positivity)) hl
  linarith only [es,mul_le_mul_of_nonneg_left he (show 0 ≤ b^2+b*x+x^2 by positivity)]

theorem chord (p : Plan) {m U q v H : ℝ} (hp : p.b ≤ 1) (hH : 0 ≤ H)
    (hr : 2*p.r*L p.x = H*(p.b^2+p.b*p.x+p.x^2))
    (hq : 2*q ≤ p.x^2+2*p.r*(p.b-p.x)) (hv : H*p.b^3 ≤ v)
    (hm : p.x ≤ m) (hu : m^2 ≤ 2*q+U)
    (hf : v ≤ H*m^3 + L m*(2*q+U-m^2)) :
    m^2-p.x^2-2*p.r*(m-p.x) ≤ U := by
  have hx := p.hr.trans p.hx
  rcases le_total m p.b with h|h
  · have h₀ : 0 < L p.x := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have h₁ : 0 < L m := lt_of_lt_of_le (by have := hx.trans hm; positivity) (le_max_right _ _)
    have he : 2*p.r*L m ≤ H*(p.b^2+p.b*m+m^2) := by
      apply le_of_mul_le_mul_right _ h₀
      linarith only [congrArg (fun y => y * L m) hr,
        mul_le_mul_of_nonneg_left (slope hx hm h hp) hH]
    apply le_of_mul_le_mul_right _ h₁
    linarith only [hv,hf,mul_le_mul_of_nonneg_right hq h₁.le,
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h)]
  linarith only [hu,hq,mul_nonneg p.hr (sub_nonneg.mpr h)]

theorem pair (p : Plan) {m U q v H t : ℝ} (hp : p.b ≤ 1) (hH : 0 ≤ H)
    (hr : 2*p.r*L p.x = H*(p.b^2+p.b*p.x+p.x^2))
    (hq : 2*q ≤ p.x^2+2*p.r*(p.b-p.x)) (hv : H*p.b^3 ≤ v)
    (hU : 0 ≤ U) (hu : m^2 ≤ 2*q+U)
    (hf : v ≤ H*m^3 + L m*(2*q+U-m^2)) (ht : 0 ≤ t) :
    t*m ≤ t^2/2 + U/2 + p.fee t :=
  p.transfer ht hU (fun hm => chord p hp hH hr hq hv hm hu hf) (by linarith)

theorem globalSum {rho h v k d m f r R z p U X Y a : ℝ}
    (he : 9*rho-5 = h+v+k+m+X+Y-d-p-f-2*R)
    (hm : m ≤ U+2*R-r) (hu : U+z ≤ d-h+p-v)
    (hk : k ≤ f-2*a^(3:ℕ)/3) :
    9*rho-5+r+z+2*a^(3:ℕ)/3 ≤ X+Y := by linarith
end
end Tariff
#print axioms Tariff.pair
#print axioms Tariff.globalSum

namespace Tariff
open Finset
noncomputable section
set_option maxHeartbeats 2500000
variable {ι : Type} [DecidableEq ι]

theorem twoColor (P : Plan) (S : Finset ι) (a s m U : ι → ℝ) {q v H d h w gap : ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hs : ∀ i ∈ S, 0 ≤ s i)
    (hw : ∑ i ∈ S, a i ≤ 1)
    (hp : P.b ≤ 1) (hH : 0 ≤ H)
    (hr : 2*P.r*L P.x = H*(P.b^2+P.b*P.x+P.x^2))
    (hq : 2*q ≤ P.x^2+2*P.r*(P.b-P.x)) (hv : H*P.b^3 ≤ v)
    (hU : ∀ i ∈ S, 0 ≤ U i) (hu : ∀ i ∈ S, m i^2 ≤ 2*q+U i)
    (hf : ∀ i ∈ S, v ≤ H*m i^3 + L (m i)*(2*q+U i-m i^2))
    (hb : 1000*P.cost ≤ 999*(q-v)) (hg : 2000*gap ≤ q-v) (hg0 : 0 ≤ gap)
    (he : (∑ i ∈ S, a i * (s i^2/2)) + Plan.energy S a s 0/4 ≤ d-h)
    (hz : (∑ i ∈ S, a i * (U i/2)) ≤ w-q) :
    (∑ i ∈ S, a i * (s i * m i)) + gap + Plan.energy S a s 0/8000 ≤ d-h+w-v := by
  let a' := fun i => 1999/2000 * a i
  have ha' : ∀ i ∈ S, 0 ≤ a' i := fun i hi => mul_nonneg (by norm_num) (ha i hi)
  have hw' : (∑ i ∈ S,a' i) ≤ 1 := by dsimp [a']; rw [← mul_sum]; linarith
  have hh := P.finite S a' s (le_refl 0) ha' hs hw'
  have hee : Plan.energy S a' s 0 = (1999/2000)^2 * Plan.energy S a s 0 := by
    unfold Plan.energy
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by dsimp [a']; ring
  have hf0 : P.fee 0 = 0 := by
    have e := sub_nonneg.mpr P.hx
    have g := sub_nonneg.mpr (P.hx.trans P.hb)
    simp [Plan.fee,Plan.u,Plan.v,Plan.z,lin,min_eq_left e,min_eq_left g,
      min_eq_left (P.hr.trans (P.hx.trans P.hb))]
  have hc0 : P.spent 0 = 0 := by
    have e := sub_nonneg.mpr P.hx
    have g := sub_nonneg.mpr (P.hx.trans P.hb)
    simp [Plan.spent,Plan.u,Plan.v,Plan.z,cube,cut,bill,min_eq_left e,min_eq_left g,
      min_eq_left (P.hr.trans (P.hx.trans P.hb)),min_eq_right (le_max_right _ (0:ℝ))]
  simp only [hf0,hc0,sub_zero] at hh
  have h1 : (∑ i ∈ S, a i * (s i * m i)) ≤
      (∑ i ∈ S, a i * (s i^2/2)) + (∑ i ∈ S, a i * (U i/2)) +
      ∑ i ∈ S, a i * P.fee (s i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (pair P hp hH hr hq hv (hU i hi) (hu i hi) (hf i hi) (hs i hi)) (ha i hi)
  have heq : (∑ i ∈ S, a' i * P.fee (s i)) = 1999/2000*(∑ i ∈ S,a i * P.fee (s i)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [a']; ring
  rw [hee,heq] at hh
  linarith only [h1,hb,hh,he,hz,hg,hg0]
end
end Tariff
#print axioms Tariff.twoColor

namespace Tariff
open Finset
set_option maxHeartbeats 1500000
theorem energyLower {ι : Type} (S : Finset ι) (a s : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hs : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ 1) :
    (∑ i ∈ S,a i * s i)^2 ≤ Plan.energy S a s 0 := by
  unfold Plan.energy
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have e : s i * s j ≤ min (s i) (s j) := by
    exact le_min (by nlinarith [(hs i hi).1,(hs j hj).2]) (by nlinarith [(hs j hj).1,(hs i hi).2])
  linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (ha i hi) (ha j hj))]

theorem exampleLoss (b : ℝ) :
    2*b*(1-b)+b-b*(1-b)^2-2*b*(1-b) = 2*b^2-b^3 := by ring

theorem stability {L U k d f v r a p m h t : ℝ}
    (ht : 0 ≤ t) (hL : L = t^2)
    (hd : d^2/8000 ≤ L)
    (hr : r^2 ≤ L)
    (he : L = d+p+f^2+2*r-h-v^2-k-m)
    (ha : U = d+p+f^2+2*r+h+v^2+k+m+a) (hh : h ≤ d)
    (hk : k ≤ f^2) (hm : m ≤ d+2*r) :
    U ≤ a+L+364*t+2*v^2+2*f^2 := by
  have hd' : d ≤ 90*t := le_of_sq_le_sq (by nlinarith [sq_nonneg t]) (by positivity)
  have hr' : r ≤ t := le_of_sq_le_sq (by nlinarith) ht
  linarith
end Tariff
#print axioms Tariff.energyLower
#print axioms Tariff.exampleLoss
#print axioms Tariff.stability
