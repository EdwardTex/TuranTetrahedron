import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Cap
set_option maxHeartbeats 1000000

-- Normalize by 3 w_i w_j. The trial removes X and fills all charged triples.
theorem saving (w F x X V : ℝ) (hw : 0<w) (hF : w≤F)
    (hx : x<1) (hX : X≤1-x^2) (hV : V≤F*x) :
    0 < w*(1-x)^2 + 2*(F-w)*(1-x) ∧ w*(1-x)^2 + 2*(F-w)*(1-x) ≤ 2*(F-V)-w*X := by
  constructor
  · linarith [mul_pos hw (sq_pos_of_pos (sub_pos.mpr hx)), mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hx.le)]
  · linarith [mul_le_mul_of_nonneg_left hX hw.le]

-- Eliminating x gives a bound using just the weights.
theorem weightOnly (w z F x : ℝ)
    (hc : w*x+z≤F) (hz : 0<z) :
    z^2-(F-w)^2 ≤ w*(w*(1-x)^2 + 2*(F-w)*(1-x)) := by
  have ha : 0 ≤ F-w*x-z := by linarith
  have hb : 0 ≤ F-w*x+z := by linarith
  linarith [mul_nonneg ha hb]

-- An arbitrary nonempty joint edit, allowing shared repair costs.
theorem cover {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (gain price : ι → ℝ) (cost : ℝ)
    (h : ∀ i ∈ s, 0 < price i ∧ price i ≤ gain i)
    (optimal : (∑ i ∈ s, gain i) - cost ≤ 0) :
    0 < (∑ i ∈ s, price i) ∧ (∑ i ∈ s, price i) ≤ cost := by
  exact ⟨Finset.sum_pos (fun i hi => (h i hi).1) hs,
    le_trans (Finset.sum_le_sum (fun i hi => (h i hi).2)) (sub_nonpos.mp optimal)⟩

-- Two states of k select two different neutral classes of i.
-- In the same head column j, move weighted amounts t in both distributions.
theorem merge (t d : ℝ) (hd : d≤2) :
    0 ≤ -(2*t^2) - d*t^2 + 2*2*t^2 := by
  linarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg t)]

-- The mass of k available to different neutral classes cannot be counted twice.
theorem capacity {ι : Type} (s : Finset ι) (L : ι → ℝ) (z F : ℝ)
    (lo : ∀ a ∈ s, z ≤ L a) (hi : (∑ a ∈ s, L a) ≤ F) :
    (s.card : ℝ) * z ≤ F := by
  have h := le_trans (Finset.sum_le_sum lo) hi
  simpa using h

end Cap
#print axioms Cap.saving
#print axioms Cap.weightOnly
#print axioms Cap.cover
#print axioms Cap.merge
#print axioms Cap.capacity

namespace Cap
-- If two variables with a universal state have the same head, a nonzero
-- mixed difference gives a simultaneous change all the way to the boundary.
theorem unitMerge (t d : ℝ) (hd : 1≤d) :
    0 ≤ -t^2-t^2+2*d*t^2 := by
  linarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg t)]

-- If every neutral is used at its own full destination and none of these
-- decisions depends on another label, some outside triple must favor U.
theorem extra (w F p E : ℝ) (hw : 0<w) (hF : w≤F) (hp : p<1)
    (stationary : w*p=F-E) : 0<E := by
  linarith [mul_lt_mul_of_pos_left hp hw]

-- The last two five-letter patterns, scaled to w_1 = w_2 = w_4 = 1.
-- z=w_0, r=w_3, s is weighted mass of the neutral selecting 3;
-- b is the mass of 3 selecting it in return.
theorem lastTwo (z r s b v : ℝ)
    (half : 2*(r+2) ≤ z+r+3)
    (large : 1<r) (cover3 : 1≤b)
    (stat0 : s-(z-s)=b-1) (stat3 : v=1-s) (pos : 0<v) : False := by
  linarith

end Cap
#print axioms Cap.unitMerge
#print axioms Cap.extra
#print axioms Cap.lastTwo
