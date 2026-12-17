import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace Exchange
set_option maxHeartbeats 1000000
variable {P t d b c p : ℝ}

-- Transfer t from the removed set to the added set.  The gap is d.
theorem forced
    (h : p - 3 * P * d + 6 * P * t - 6 * t ^ 2 ≤ p) :
    P * (2 * t - d) ≤ 2 * t ^ 2 := by
  nlinarith

theorem margin (hP : 0 < P) (hb : 0 < b) (hd : d < b)
    (h : ∀ t : ℝ, 0 < t → t ≤ b → p - 3 * P * d + 6 * P * t - 6 * t ^ 2 ≤ p) :
    P ≤ 2 * d := by
  by_cases hm : P/2 ≤ b
  · have he := forced (h (P/2) (by positivity) hm)
    apply le_of_not_gt
    intro hh
    nlinarith [mul_pos hP (show 0 < P - 2*d by linarith)]
  · have he := forced (h b hb le_rfl)
    nlinarith [mul_lt_mul_of_pos_left hd hP, mul_lt_mul_of_pos_right (show 2*b < P by linarith) hb]

-- Quadratic tangent at a fixed direction.
theorem tangent {a u v h k l : ℝ} (hcurv : h - 2*k + l ≤ 0)
    (hgrad : k - l ≤ u - v) :
    a - 2*u + h ≤ a - 2*v + l := by linarith
theorem second (h : ∀ t : ℝ, 0 < t → t ≤ b → p + c*t^2 + d*t^3 ≤ p)
    (hb : 0 < b) : c ≤ 0 := by
  by_contra! hc
  obtain ⟨t,ht,hb',hq⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ b ∧ 0 < c + d*t := by
    by_cases hd : 0 ≤ d
    · exact ⟨b,hb,le_rfl,by positivity⟩
    · have hd' : 0 < -d := by linarith
      let s : ℝ := c / (-d) / 2
      have hs : 0 < s := by unfold s; positivity
      have he : (-d)*s = c/2 := by
        unfold s
        rw [← mul_div_assoc, mul_div_cancel₀ _ (ne_of_gt hd')]
      refine ⟨min b s, lt_min hb hs, min_le_left _ _, ?_⟩
      linarith [mul_le_mul_of_nonneg_left (min_le_right b s) hd'.le]
  have hv := mul_pos (sq_pos_of_pos ht) hq
  nlinarith [h _ ht hb']
theorem gain (ht : 0 < t) :
    (63:ℝ)/121 < 63/121 + 69*t^2 + 30084*t^3 := by
  have hh : (0:ℝ) < 69*t^2 + 30084*t^3 := by positivity
  linarith
end Exchange

namespace Exchange
-- A clone with a different maximal independent set pays a cubic cost.
theorem clone {c K t x : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hs : 9*K^2*t < 12*c) :
    -c*x^2 + 3*K*t^2*x - 3*t^3 < 0 := by
  have h := mul_pos (sub_pos.mpr hs) (pow_pos ht 3)
  have h' : 0 < 4*c*(c*x^2 - 3*K*t^2*x + 3*t^3) := by
    nlinarith only [h,sq_nonneg (2*c*x - 3*K*t^2)]
  have ha : 0 < c*x^2 - 3*K*t^2*x + 3*t^3 :=
    pos_of_mul_pos_right h' (by positivity)
  linarith
theorem six {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/2000) :
    (63:ℝ)/121 < 63/121 + 336/11*t^2 - 43689*t^3 := by
  have h : 0 < 336/11 - 43689*t := by linarith
  nlinarith only [mul_pos h (sq_pos_of_pos ht)]
end Exchange
