import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Reserve
open Finset
set_option maxHeartbeats 2500000
noncomputable section

-- T>0 on a marked pair. The term with p is the two missing link rows.
lemma pair {T m p g : ℝ} (ht : 0 < T) (hp : m^2 ≤ p)
    (hg : 2*T*g = T^2-2*T*m+p) (l : ℝ) :
    (l-l^2/2)*T-l*m ≤ g := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [hg,hp,sq_nonneg ((1-l)*T-m)]

lemma tangent {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r*s^2 - 2*s^3/3 ≤ r^3/3 := by
  linarith only [mul_nonneg (sq_nonneg (s-r)) (show 0 ≤ 2*s+r by positivity)]

lemma small {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 5*a ≤ 4) :
    23*a^3/64 ≤ a^3/2 + (1-2*a)*s^2 + 2*s^3/3 := by
  linarith only [tangent (r:=3*a/4) (by positivity) hs,
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg s)]

lemma large {a s : ℝ} (ha : 4 ≤ 5*a) (hs : 0 ≤ s) (hu : a ≤ 1) :
    28*a^3/81 ≤ 7*a^3/9-a^2/3 + (4/3-2*a)*s^2 + 2*s^3/3 := by
  have q : 0 ≤ 181*a^2 - 224*a + 64 := by
    linarith only [sq_nonneg (5*a-4), ha]
  linarith only [tangent (r:=2*a-4/3) (by linarith) hs,
    mul_nonneg (sub_nonneg.mpr hu) q]

-- r = charge on triples with a majority in the block, g = gap on its internal pairs.
lemma block {a s P h r g t m : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1)
    (hs : 0 ≤ s) (hp : 0 ≤ P)
    (hh : h ≤ a*s^2 - 2*s^3/3)
    (hr : a*(a^2-P)/2 - h + (1-a)*(s^2-P) ≤ r)
    (ht : a^3 - 2*a*P ≤ t)
    (hm : m ≤ a^2-s^2)
    (hg : ∀ l : ℝ, (l-l^2/2)*t-l*m ≤ g) :
    28*a^3/81 ≤ r + g + (1+a/18)*P := by
  rcases le_total (5*a) 4 with h1|h1
  · linarith only [small ha hs h1,hh,hr,hg 0,mul_nonneg ha hp,show 0 ≤ a^3 by positivity]
  · linarith only [large h1 hs hu,hh,hr,ht,hm,hg (1/3)]

lemma packing {ι : Type*} (I : Finset ι) (a s P h r g t m : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hu : ∀ i ∈ I, a i ≤ 1)
    (hs : ∀ i ∈ I, 0 ≤ s i) (hp : ∀ i ∈ I, 0 ≤ P i)
    (hh : ∀ i ∈ I, h i ≤ a i*(s i)^2 - 2*(s i)^3/3)
    (hr : ∀ i ∈ I, a i*((a i)^2-P i)/2 - h i + (1-a i)*((s i)^2-P i) ≤ r i)
    (ht : ∀ i ∈ I, (a i)^3 - 2*a i*P i ≤ t i)
    (hm : ∀ i ∈ I, m i ≤ (a i)^2-(s i)^2)
    (hg : ∀ i ∈ I, ∀ l : ℝ, (l-l^2/2)*t i-l*m i ≤ g i)
    {L : ℝ} (hL : ∑ i ∈ I, (r i+g i) ≤ L) :
    28*(∑ i ∈ I, (a i)^3)/81 ≤ L + ∑ i ∈ I, (1+a i/18)*P i := by
  have u := sum_le_sum (s:=I) (fun i hi =>
    block (ha i hi) (hu i hi) (hs i hi) (hp i hi) (hh i hi)
      (hr i hi) (ht i hi) (hm i hi) (hg i hi))
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, sum_add_distrib] at u ⊢
  rw [sum_add_distrib] at hL
  exact u.trans (add_le_add hL le_rfl)

lemma globalBound {rho hA hB hC b c dA dB dC M O R S L error z y : ℝ}
    (mass : 9*rho-5 = hA+hB+hC+M+O+b+c-dA-dB-dC-2*R)
    (overlap : O ≤ 2*R-S)
    (reserve : 28*z^3/81 ≤ L+error)
    (pay : L ≤ dA-hA-M+dC)
    (cover : 2*y^3/3 ≤ dB-hB)
    (hd : dB = y^2) :
    9*rho-5+S+z^3/81+(y-z)^2*(2*y+z)/3 ≤ b-z*dB+c+hC+error := by
  linarith only [mass,overlap,reserve,pay,cover,congrArg (fun x => z*x) hd]
#print axioms pair
#print axioms tangent
#print axioms small
#print axioms large
#print axioms block
#print axioms packing
#print axioms globalBound
end
end Reserve

namespace Reserve
open Finset
noncomputable section

lemma half {a s P h r : ℝ}
    (hs : 0 ≤ s)
    (hh : h ≤ a*s^2 - 2*s^3/3)
    (hr : a*(a^2-P)/2 - h + a*(s^2-P) ≤ r) :
    a^3/2 ≤ r + 3*a*P/2 := by
  linarith only [hh,hr,
    show 0 ≤ s^3 by positivity]

lemma smallBlocks {rho hA hB hC b c dA dB dC M O R S L error z y : ℝ}
    (mass : 9*rho-5 = hA+hB+hC+M+O+b+c-dA-dB-dC-2*R)
    (overlap : O ≤ 2*R-S)
    (reserve : z^3/2 ≤ L+error)
    (pay : L ≤ dA-hA-M+dC)
    (cover : 2*y^3/3 ≤ dB-hB)
    (hd : dB = y^2) :
    9*rho-5+S+z^3/6+(y-z)^2*(2*y+z)/3 ≤ b-z*dB+c+hC+error := by
  linarith only [mass,overlap,reserve,pay,cover,congrArg (fun x => z*x) hd]

lemma row {ι : Type*} (I : Finset ι) (w t : ι → ℝ) {p d : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hp : 0 ≤ p) (hd : 0 < d)
    (ht : ∀ i ∈ I, d ≤ t i) (hw' : ∑ i ∈ I, w i = d) :
    ∑ i ∈ I, w i * (p/t i) ≤ p := by
  calc
    _ ≤ ∑ i ∈ I, w i * (p/d) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp hd (ht i hi)) (hw i hi)
    _ = p := by rw [← sum_mul, hw', mul_div_cancel₀ _ hd.ne']

#print axioms half
#print axioms smallBlocks
#print axioms row
end
end Reserve

namespace Reserve
lemma improved {a s u h r : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (hu' : u ≤ a) (hh : h ≤ a*s^2 - 2*s^3/3)
    (hr : a*(a^2-u^2)/2-h+a*max (s^2-u^2) 0 ≤ r) :
    a^3/2-3*a*u^2/2+2*u^3/3 ≤ r := by
  rcases le_total s u with h1|h1
  · rw [max_eq_right (by nlinarith : s^2-u^2 ≤ 0)] at hr
    have hh' := tangent hu hs
    linarith only [hh,hr,hh',mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u^2-s^2 by nlinarith)]
  · rw [max_eq_left (by nlinarith : 0 ≤ s^2-u^2)] at hr
    linarith only [hh,hr,mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ u^2+u*s+s^2 by positivity)]
#print axioms improved
end Reserve

namespace Reserve
lemma ninth {a u r : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hr : a^3/2-3*a*u^2/2+2*u^3/3 ≤ r) :
    29*a^3/81 + 7*a*(a^2/9-u^2)/6 ≤ r := by
  linarith only [hr,tangent (show 0 ≤ a/3 by positivity) hu]

lemma conclusion {rho b c v d S L z y : ℝ}
    (ineq : 9*rho-5+S+L+2*y^3/3 ≤ b+c+v)
    (hL : 29*z^3/81 ≤ L) (hd : d = y^2)
    (hb : b ≤ z*d) (hc : c+v ≤ 2*z^3/81)
    (hs : 0 ≤ S) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    rho ≤ 5/9 := by
  linarith only [ineq,hL,congrArg (fun x => z*x) hd,hb,hc,hs,
    mul_nonneg (sq_nonneg (y-z)) (show 0 ≤ 2*y+z by positivity)]
#print axioms ninth
#print axioms conclusion
end Reserve
