import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Inlet
set_option maxHeartbeats 2000000
noncomputable section

-- R = E(2q+i), V its variance, I = E i², D = E|1-2q-i|.
-- The parameters are the averaged inequalities in the proof.
theorem dispersion (R V I D : ℝ)
    (v : V ≤ 1/10000) (r : 0 ≤ R) (jensen : R^2/9 ≤ I)
    (tiny : 5/216 < 5/162*R + 405/32*(R^3 + (2+2*R)*V))
    (low : 5/9 ≤ 3/5 - 4/5*R + 13/10*R^2 + 3/5*V + 21/4000)
    (medium : 5/9 ≤ 3/5 - 4/5*R + 13/12*R^2 + 33/20*V + 17/2000 + 13/20*I)
    (pay : ∀ u : ℝ, 31/100 ≤ u → R+1/50 ≤ 2*u →
      43/108*(I-4*u^2/27) ≤ (R-2/3)^2 + V + 1/4000)
    (price : 0 ≤ 5*(1-R)^2 - (1-R) + 81/16*V)
    (clip : D ≤ 81/16*(V + (max (1-R) 0)^2))
    (abs : 1-R ≤ D) (nn : 0 ≤ D) :
    83/100 < R ∧ D ≤ 37*V := by
  have h : 1/10 < R := by
    by_contra! h
    have h3 := pow_le_pow_left₀ r h 3
    linarith [mul_nonneg (show 0 ≤ 2+2*R by linarith) (sub_nonneg.mpr v)]
  have h2 : 1/2 < R := by
    by_contra! b
    linarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr b)]
  have h3 : 3/5 < R := by
    by_contra! b
    linarith [pay (31/100) le_rfl (by linarith),
      mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr b)]
  have h4 : 801/1000 < R := by
    by_contra! b
    linarith [pay ((R+1/50)/2) (by linarith) (by linarith),
      mul_nonneg (sub_nonneg.mpr h3.le) (sub_nonneg.mpr b)]
  have h5 : 83/100 < R := by
    by_contra! b
    linarith [mul_nonneg (sub_nonneg.mpr h4.le) (sub_nonneg.mpr b)]
  refine ⟨h5,?_⟩
  rcases le_total (1-R) 0 with a|a
  · rw [max_eq_right a] at clip
    linarith
  · rw [max_eq_left a] at clip
    linarith [mul_nonneg a (sub_nonneg.mpr h5.le)]

theorem support (D P : ℝ) (nn : 0 ≤ D) (clip : D ≤ 81/16*P) (b : P ≤ 19/100*D) :
    D = 0 := by linarith

theorem normalized (V D : ℝ) (nn : 0 ≤ D) (v : V ≤ D/100000) (d : D ≤ 37*V) :
    D = 0 := by linarith

theorem tail (V B u : ℝ) (v : V ≤ 1/100000)
    (b : B ≤ 25/4*V) (lo : 31/100 ≤ u) : B/u ≤ 1/4000 := by
  exact (div_le_iff₀ (show 0 < u by linarith)).mpr (by linarith)

theorem root (q i : ℝ) (h : 2*q+i=1) (z : q=i) :
    q=1/3 ∧ i=1/3 := by constructor <;> linarith

#print axioms dispersion
#print axioms support
#print axioms normalized
#print axioms tail
#print axioms root
end
end Inlet
