import Mix
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]
variable (w : V → ℝ) (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)

lemma av_sub (w : V → ℝ) (f g : V → ℝ) :
    av w (fun i => f i - g i) = av w f - av w g := by
  simp [av,mul_sub,Finset.sum_sub_distrib]
lemma av_rate (w : V → ℝ) (i : J) (g : V → ℝ) :
    av w (fun j => rate i * g j) = rate i * av w g := av_mul _ _ _
lemma av_dot (w : V → ℝ) (g : V → ℝ) :
    av w (fun j => 81/3600000000000000 * g j) = 81/3600000000000000 * av w g :=
    av_mul _ _ _

lemma decompose (hw : ∑ i, w i = 1) :
    triple w (fun i j k => surplus (u i) (u j) (u k) (t i j) (t k i) (f i j k)) =
    (oldDegree w u t - 5/9) + (av w fun i => rate (u i)*(degree w u t f i - 5/9)) +
    (81/3600000000000000) * (av w fun i => av w fun j => av w fun k =>
      (dot (u i) (u j) (u k) : ℝ)) + defects w u / 120000 := by
  unfold triple surplus oldDegree degree defects
  simp only [av_add, av_const w hw, av_sub, av_rate, av_dot]
  unfold bias
  simp only [div_eq_mul_inv]
  simp only [av,Finset.sum_mul]
  simp only [mul_assoc]

lemma pay (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (h : triple w (fun i j k => surplus (u i) (u j) (u k) (t i j) (t k i) (f i j k)) ≤ 0) :
    (oldDegree w u t - 5/9) + (av w fun i => rate (u i)*(degree w u t f i - 5/9)) +
       defects w u / 120000 ≤ 0 := by
  rw [decompose w u t f hw] at h
  have hv : 0 ≤ av w fun i => av w fun j => av w fun k => (dot (u i) (u j) (u k) : ℝ) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ?_
    exact dot_nonneg w u (u i)
  linarith only [h,hv]

lemma stable (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (h : triple w (fun i j k => surplus (u i) (u j) (u k) (t i j) (t k i) (f i j k)) ≤ 0)
    (hdeg : ∀ i, 5/9 ≤ degree w u t f i) :
    oldDegree w u t + defects w u / 120000 ≤ 5/9 := by
  have hv : 0 ≤ av w fun i => rate (u i)*(degree w u t f i - 5/9) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ?_
    refine mul_nonneg ?_ (sub_nonneg.mpr (hdeg i))
    unfold rate
    have hp : (0:ℝ) ≤ price (u i) := by exact_mod_cast (pricesOK (u i)).1
    positivity
  linarith only [hv,pay w u t f h0 hw h]
end Braid
