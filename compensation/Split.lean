import Raw
namespace Budget
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} (H : V → V → V → Bool) (f : V → Fin 3) (a : Fin 3 → V)

/-- A missing triple with no wedge and no witness shared by its three labels. -/
def missed (x y z : V) : Prop :=
  H x y z = false ∧ wedge H f a x y z = false ∧ wedge H f a y z x = false ∧
  wedge H f a z x y = false ∧ (f x = f y → f x = f z →
    raw H f a x y = true ∨ raw H f a y z = true ∨ raw H f a z x = true)
open Classical in
def debit (x y z : V) : ℝ :=
  if x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ missed H f a x y z then 1 else 0

lemma debitLocal (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H) (x y z : V) :
    ind (H x y z) + score H f a x y z + score H f a y z x +
      score H f a z x y + same f x y * same f x z + debit H f a x y z ≤ 1 := by
  classical
  unfold debit
  split
  next h =>
    obtain ⟨_,_,_,h₀,h₁,h₂,h₃,r⟩ := h
    unfold score overlap
    rw [←cyc y z x,←cyc x y z]
    by_cases t : f x = f y ∧ f x = f z
    · have q := t.1.symm.trans t.2
      simp only [h₀,h₁,h₂,h₃,if_pos t,if_pos (And.intro q t.1.symm),
        if_pos (And.intro t.2.symm q.symm),same,if_pos t.1,if_pos t.2]
      have nn : ∀ b : Bool, 0 ≤ ind b := by intro b; cases b <;> norm_num [ind]
      have u := nn (raw H f a x y)
      have v := nn (raw H f a y z)
      have w := nn (raw H f a z x)
      have e : ind false = 0 := rfl
      have d : ind true = 1 := rfl
      rcases r t.1 t.2 with k | k | k <;> rw [k,e,d] <;> linarith
    · have u : ¬(f y = f z ∧ f y = f x) :=
        fun h => t ⟨h.2.symm,h.2.symm.trans h.1⟩
      have v : ¬(f z = f x ∧ f z = f y) :=
        fun h => t ⟨h.1.symm.trans h.2,h.1.symm⟩
      have zero : same f x y * same f x z = 0 := by
        by_cases e : f x = f y
        · simp [same,show f x ≠ f z from fun p => t ⟨e,p⟩]
        · simp [same,e]
      simp only [if_neg t,if_neg u,if_neg v,zero,h₀,h₁,h₂,h₃]
      norm_num [ind]
  next => simpa using rawLocal H f a cyc flip free x y z

variable [Fintype V] (w : V → ℝ)
theorem debitBound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H) :
    tri w (fun x y z => ind (H x y z)) + 3 * tri w (score H f a) +
    avg w (fun x => (cell w f x)^2) + tri w (debit H f a) ≤ 1 := by
  have t := mono w pos fun x => mono w pos fun y => mono w pos fun z =>
    debitLocal H f a cyc flip free x y z
  have h := rotate w (score H f a)
  have h' := rotate w (fun x y z => score H f a y z x)
  unfold tri at h h' ⊢
  simp only [add w,const w hw] at t
  rw [h',h] at t
  have b : ∀ i, avg w (fun y => avg w fun z => same f i y * same f i z) =
      (cell w f i)^2 := fun i => squareAvg w (same f i)
  simp_rw [b] at t
  linarith only [t]

/-- Transferring a deterministic lower bound under any mixture of labelings.
    Only the expected debit on distinct original types needs to be preserved. -/
theorem mixedDebit {I : Type} [Fintype I] (u : I → ℝ) (F : I → V → Fin 3)
    (hu : ∑ i, u i = 1) (pos : ∀ i, 0 ≤ u i)
    (low : ℝ) (pure : ∀ g, low ≤ tri w (debit H g a))
    (p s m : ℝ) (budget : p + 3*s + m + avg u (fun i => tri w (debit H (F i) a)) ≤ 1) :
    3*s + m ≤ 1 - p - low := by
  have h := mono u pos fun i => pure (F i)
  rw [const u hu] at h
  linarith
lemma trapGap (s m : ℝ) (b : 3*s + m ≤ 1 - 693/1331 - 60/1331)
    (h : 1/9 ≤ m) : 3*s + m < 4/9 ∧ s < 1/9 := by constructor <;> linarith
#print axioms debitBound
#print axioms mixedDebit
#print axioms trapGap
end
end Budget
