import Transfer

/-! Extremal density for simple symmetric 0-1 tensors. At n ≥ 3, the
numerator counts each edge in six orders and the denominator is (n)₃.
Use limsup so no existence or convergence hypothesis is needed. -/
noncomputable section
namespace Tide
open Filter Topology
def densities (n : ℕ) : Set ℝ :=
  {d | ∃ H : Kernel (Fin n), Free H ∧ density H = d}
def extremal (n : ℕ) := sSup (densities n)
def tetrahedronDensity := limsup extremal atTop
def correction (n : ℕ) : ℝ := (1-(n:ℝ)⁻¹) * (1-2*(n:ℝ)⁻¹)

theorem empty_mem (n : ℕ) : (0:ℝ) ∈ densities n := by
  refine ⟨fun _ _ _ => 0, ?_, by simp [density]⟩
  constructor <;> intros <;> simp

theorem upper_of_certificate {R : Seven → Row} (p : Priced R) (d : Decomposes R) :
    tetrahedronDensity ≤ U := by
  have hlim : Tendsto (fun n => U / correction n) atTop (𝓝 U) := by
    have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    have hc : Tendsto correction atTop (𝓝 1) := by
      simpa [correction] using ((tendsto_const_nhds (x := (1:ℝ)) |>.sub inv).mul
        (tendsto_const_nhds (x := (1:ℝ)) |>.sub (inv.const_mul 2)))
    simpa using (tendsto_const_nhds (x := U)).div hc one_ne_zero
  have lower : IsCoboundedUnder (· ≤ ·) atTop extremal := by
    apply IsCoboundedUnder.of_frequently_ge (a:=(0:ℝ))
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
    have h : (2:ℝ) < n := by exact_mod_cast hn
    apply Real.sSup_nonneg
    rintro _ ⟨H,hH,rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => by rcases hH.bit i j k with e|e <;> simp [e])
      (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  suffices h : extremal ≤ᶠ[atTop] (fun n => U / correction n) from
    (limsup_le_limsup h lower hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  have h : (2:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < n := by omega
  have hc : 0 < correction n := by
    have a : (0:ℝ) < n := by positivity
    apply mul_pos <;> apply sub_pos.mpr
    · simpa [one_div] using (div_lt_one a).mpr (show (1:ℝ) < n by linarith)
    · rw [← div_eq_mul_inv]
      exact (div_lt_one a).mpr h
  apply csSup_le ⟨0,empty_mem n⟩
  rintro _ ⟨H,hH,rfl⟩
  apply (le_div_iff₀ hc).mpr
  rw [correction, ← mul_assoc, ← sampling hn H]
  apply weighted (certify p d hH)
  refine ⟨fun i => by unfold uniform; positivity, ?_⟩
  simp [uniform, ne_of_gt hp]

#print axioms upper_of_certificate
end Tide
