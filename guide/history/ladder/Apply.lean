import Ladder
namespace Price
set_option maxHeartbeats 2200000
lemma weight {A g m r w : ℝ} (hg : 0 ≤ g) (ha : (m-1)^2 ≤ 2*A)
    (hh : 0 ≤ r) (hw : w ≤ max (1-3*r) 0)
    (hc : (1-r)*A-r*(m-1) ≤ g) :
    w*A ≤ g + (if 3*r < 1 then r/4 else 0) := by
  have hA : 0 ≤ A := by linarith [sq_nonneg (m-1)]
  split
  · next h =>
    rw [max_eq_left (by linarith : 0 ≤ 1-3*r)] at hw
    have H : m-1 ≤ 2*A+1/4 := by linarith only [ha,sq_nonneg (m-3/2)]
    linarith only [hc,mul_le_mul_of_nonneg_left H hh,mul_le_mul_of_nonneg_right hw hA]
  · next h =>
    rw [max_eq_right (by linarith : 1-3*r ≤ 0)] at hw
    linarith only [hg,mul_nonpos_of_nonpos_of_nonneg hw hA]

lemma layer {s a m p r g : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ a)
    (hr : s*r=s-1) (he : 2*s*g=s^2-2*s*m+p-(max (s-a) 0)^2) :
    (1-r)*((1-2*m+p)/2)-r*(m-1) ≤ g := by
  have h : max (s-a) 0 ≤ s-1 := max_le (by linarith) (by linarith)
  have l := pow_le_pow_left₀ (le_max_right _ _) h 2
  apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
  have e := congrArg (fun x : ℝ => x*(p-1)) hr
  dsimp at e
  linarith only [l,e,he]

lemma wprod {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    max (1-3*i) 0 * max (1-3*j) 0 ≤ max (1-3*max i j) 0 := by
  rcases le_total i j with h|h
  · rw [max_eq_right h]
    exact mul_le_of_le_one_left (le_max_right _ _) (max_le (by linarith) (by norm_num))
  · rw [max_eq_left h]
    exact mul_le_of_le_one_right (le_max_right _ _) (max_le (by linarith) (by norm_num))

lemma square {r M p : ℝ} (hr : 0 ≤ r) (he : 7*r^2+7*r=2)
    (hp : (28+14*r)/48*M^2 ≤ p) :
    r/2 ≤ 1/2-M+p := by
  have t := congrArg (fun z : ℝ => z*M^2) (Ladder.constant he)
  dsimp at t
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-r) by linarith [(Ladder.alphaRange hr he).2])
  linarith only [t,sq_nonneg (M-(1-r)),mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 2*(1-r) by linarith [(Ladder.alphaRange hr he).2])]

lemma numeric {r : ℝ} (hr : 0 ≤ r) (he : 7*r^2+7*r=2) :
    2319/10000 ≤ r := by
  by_contra! h
  have e : r^2 ≤ (2319/10000)^2 := by nlinarith
  linarith

lemma scale {r u e : ℝ} (hr : 0 ≤ r) (he : 7*r^2+7*r=2)
    (hu : 1-3*e ≤ u) (hh : 3*e ≤ 1) :
    2319/20000*(1-3*e)^2 ≤ r/2*u^2 := by
  have t : (1-3*e)^2 ≤ u^2 := by nlinarith
  linarith only [t,mul_le_mul_of_nonneg_right (numeric hr he) (sq_nonneg u)]

lemma anyStep {e : ℝ} (h : e ≤ 1/67) :
    1/12+e/2+e ≤ 2319/20000*(1-3*e)^2 := by
  have t : (1-3/67:ℝ)^2 ≤ (1-3*e)^2 := by nlinarith
  linarith
lemma noDrop {e : ℝ} (h : e ≤ 1/36) :
    1/12+e/2 ≤ 2319/20000*(1-3*e)^2 := by
  have t : (1-3/36:ℝ)^2 ≤ (1-3*e)^2 := by nlinarith
  linarith
lemma sparse {e : ℝ} (h : e ≤ 1/38) :
    1/12+e ≤ 2319/20000*(1-e)^2 := by
  have t : (1-1/38:ℝ)^2 ≤ (1-e)^2 := by nlinarith
  linarith
#print axioms weight
#print axioms layer
#print axioms wprod
#print axioms square
#print axioms numeric
#print axioms scale
#print axioms anyStep
#print axioms noDrop
#print axioms sparse
end Price
