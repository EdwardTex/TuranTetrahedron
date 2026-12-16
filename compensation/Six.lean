import Budget
namespace Budget
noncomputable section
-- The two directions are (e₀+e₂)/2 and -e₁, where each eᵢ is
-- the difference of two point masses. The matrix uses negative codegrees.
def twoForm (A B C x y : ℝ) := A*x^2 - 2*B*x*y + C*y^2

lemma trialValue (s t : ℝ) :
    twoForm (s-2*t) (s-t) s (2*s-t) (2*s-3*t) = -4*t^2*(s-t) := by
  unfold twoForm
  ring

theorem sixGap (A B C s t ε : ℝ) (ht : 0 < t) (hs : 2*t ≤ s)
    (psd : ∀ x y, 0 ≤ twoForm A B C x y)
    (ha : A ≤ s-2*t+ε) (hb : s-t-ε ≤ B) (hc : C ≤ s+ε) :
    t^2 ≤ 4*(s-t)*ε := by
  let x := 2*s-t
  let y := 2*s-3*t
  have hx : 0 ≤ x := by unfold x; linarith
  have hy : 0 ≤ y := by unfold y; linarith
  have h : 0 ≤ twoForm (s-2*t+ε) (s-t-ε) (s+ε) x y := by
    have k := psd x y
    unfold twoForm at *
    linarith only [k,mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hb (mul_nonneg hx hy),
      mul_le_mul_of_nonneg_right hc (sq_nonneg y)]
  have e : twoForm (s-2*t+ε) (s-t-ε) (s+ε) x y =
      4*(s-t)*(4*(s-t)*ε - t^2) := by unfold x y twoForm; ring
  rw [e] at h
  by_contra! r
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr r))

-- The two opposite perturbations cancel all odd terms of the cubic density.
lemma escape (p q u c : ℝ) (hq : 0 < q) (hu : 0 < u) :
    p < p+3*u^2*q+u^3*c ∨ p < p+3*u^2*q-u^3*c := by
  have h := mul_pos (mul_pos (by norm_num : (0:ℝ)<3) (mul_pos hu hu)) hq
  by_cases e : 0 ≤ u^3*c
  · left; linarith
  · right; linarith

#print axioms sixGap
#print axioms trialValue
#print axioms escape
end
end Budget
