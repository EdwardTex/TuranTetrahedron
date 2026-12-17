import Window

/- The odd cubic may be replaced by any continuous odd function of the
three free coordinates, after the last two coordinates have been filled in. -/
namespace Swivel
noncomputable section

def side (r s t : ℝ) : Prop :=
  (-1 ≤ r ∧ r ≤ 1) ∧ (-1 ≤ s ∧ s ≤ 1) ∧ (-1 ≤ t ∧ t ≤ 1) ∧
  ((s = -1 ∧ t = 1) ∨ (r = -1 ∧ t = 1) ∨ (r = -1 ∧ s = 1))

private lemma cross (f : ℝ → ℝ) (hc : Continuous f)
    (h : f (-1) * f 1 ≤ 0) : ∃ x ∈ Set.Icc (-1:ℝ) 1, f x = 0 := by
  have step : (0:ℝ) ∈ f '' Set.Icc (-1:ℝ) 1 := by
    rcases mul_nonpos_iff.mp h with h | h
    · apply intermediate_value_Icc' (by norm_num) hc.continuousOn
      exact ⟨h.2,h.1⟩
    · apply intermediate_value_Icc (by norm_num) hc.continuousOn
      exact ⟨h.1,h.2⟩
  exact step

theorem oddPath (F : ℝ → ℝ → ℝ → ℝ)
    (c₁ : Continuous (fun x => F x (-1) 1))
    (c₂ : Continuous (fun y => F (-1) y 1))
    (c₃ : Continuous (fun z => F (-1) 1 z))
    (odd : F (-1) 1 (-1) = -F 1 (-1) 1) :
    ∃ r s t, side r s t ∧ F r s t = 0 := by
  by_cases a : F (-1) (-1) 1 * F 1 (-1) 1 ≤ 0
  · obtain ⟨r,hr,h⟩ := cross _ c₁ a
    exact ⟨r,-1,1,⟨hr,by constructor <;> norm_num,by constructor <;> norm_num,
      Or.inl ⟨rfl,rfl⟩⟩,h⟩
  by_cases b : F (-1) (-1) 1 * F (-1) 1 1 ≤ 0
  · obtain ⟨s,hs,h⟩ := cross _ c₂ b
    exact ⟨-1,s,1,⟨by constructor <;> norm_num,hs,by constructor <;> norm_num,
      Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,h⟩
  have d : F (-1) 1 (-1) * F (-1) 1 1 ≤ 0 := by
    rw [odd,neg_mul,neg_nonpos]
    rcases mul_pos_iff.mp (lt_of_not_ge a) with u | u <;>
      rcases mul_pos_iff.mp (lt_of_not_ge b) with v | v
    · exact (mul_pos u.2 v.2).le
    · linarith [u.1,v.1]
    · linarith [u.1,v.1]
    · exact (mul_pos_of_neg_of_neg u.2 v.2).le
  obtain ⟨t,ht,h⟩ := cross _ c₃ d
  exact ⟨-1,1,t,⟨by constructor <;> norm_num,by constructor <;> norm_num,ht,
    Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,h⟩

theorem fillTwo {u v w d e r s t : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w)
    (hd : w ≤ d) (he : d ≤ e) (h : side r s t) :
    let z := -(u*r+v*s+w*t)/2
    u*r+v*s+w*t+z+z = 0 ∧ (-d ≤ z ∧ z ≤ d) ∧ (-e ≤ z ∧ z ≤ e) ∧
    (r = 1 ∨ s = 1 ∨ t = 1) ∧ (r = -1 ∨ s = -1 ∨ t = -1) := by
  dsimp only
  obtain ⟨⟨r₁,r₂⟩,⟨s₁,s₂⟩,⟨t₁,t₂⟩,hp⟩ := h
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [true_or, or_true, and_true] <;> refine ⟨by ring, ⟨?_,?_⟩, ?_⟩ <;>
    first | constructor <;> nlinarith | nlinarith

theorem mixedIdentity (p a q c : ℝ) (same : p - 3*q + c = p - 3*q - c) :
    c = 0 ∧ (3*((p+q)-a) ≤ a-(p-3*q) ↔ p ≤ a) := by
  constructor
  · linarith
  · constructor <;> intro <;> linarith

#print axioms oddPath
#print axioms fillTwo
#print axioms mixedIdentity
end
end Swivel
