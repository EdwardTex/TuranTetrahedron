import GeneralizedFDF.Model

open Pivot Finset

namespace GeneralizedFDF

noncomputable section

namespace Model
variable {V : Type} [Fintype V] (G : Model V)

theorem centered_envelope :
    G.p ≤ 4/7 - 7/4 * (I G.w G.b - 3/7)^2 - 6 * G.D - 2 * G.gap := by
  linarith [G.envelope]

theorem sparse (h : 11/21 ≤ I G.w G.b) : G.p ≤ 5/9 := by
  linarith [G.envelope,G.D_nonneg,G.gap_nonneg,sq_nonneg (I G.w G.b - 11/21)]

theorem loss_suffices (h : 1/63 ≤ 6 * G.D + 2 * G.gap) : G.p ≤ 5/9 := by
  linarith [G.centered_envelope,sq_nonneg (I G.w G.b - 3/7)]

theorem necessary (h : 5/9 < G.p) :
    1/3 < I G.w G.b ∧ I G.w G.b < 11/21 ∧
    7/4 * (I G.w G.b - 3/7)^2 + 6 * G.D + 2 * G.gap < 1/63 := by
  refine ⟨lt_of_not_ge (fun ht => not_le_of_gt h (G.dense ht)),
    lt_of_not_ge (fun ht => not_le_of_gt h (G.sparse ht)), ?_⟩
  linarith [G.centered_envelope]

end Model

namespace Cyclic

def arrow (x y : Fin 3) : ℕ := if y = x+1 then 1 else 0

def face (x y z : Fin 3) : ℕ :=
  if (x = y ∧ z = x+1) ∨ (y = z ∧ x = y+1) ∨ (z = x ∧ y = z+1) ∨
    (x ≠ y ∧ y ≠ z ∧ z ≠ x) then 1 else 0

private lemma trich : ∀ (x y : Fin 3),
    (arrow x y = 1 ∧ arrow y x = 0) ∨ (arrow x y = 0 ∧ arrow y x = 1) ∨
    (arrow x y = 0 ∧ arrow y x = 0) := by decide

private lemma bin : ∀ (x y z : Fin 3), face x y z = 0 ∨ face x y z = 1 := by decide
private lemma swap : ∀ (x y z : Fin 3), face x y z = face y x z := by decide
private lemma cyc : ∀ (x y z : Fin 3), face x y z = face y z x := by decide

private lemma source : ∀ (x y z : Fin 3), arrow x y = 1 → arrow x z = 1 →
    face x y z = 0 := by decide

private lemma isolated : ∀ (x y z : Fin 3), arrow x y = 0 → arrow y x = 0 →
    arrow x z = 0 → arrow z x = 0 → face x y z = 0 := by decide

private lemma free : ∀ (x y z t : Fin 3), face x y z + face y z t +
    face z t x + face t x y ≤ 3 := by decide

def model : Model (Fin 3) where
  w _ := 1/3
  hw := by intro; norm_num
  total := by norm_num
  arc x y := arrow x y
  trich := by intro x y; exact_mod_cast trich x y
  H x y z := face x y z
  bounds := by
    intro x y z
    rcases bin x y z with h|h <;> norm_num [h]
  swap := by intro x y z; exact_mod_cast swap x y z
  cyc := by intro x y z; exact_mod_cast cyc x y z
  source := by intro x y z; exact_mod_cast source x y z
  isolated := by intro x y z; exact_mod_cast isolated x y z
  free := by intro x y z t; exact_mod_cast free x y z t

end Cyclic

open Cyclic

theorem sharp : ∃ G : Model (Fin 3), G.Binary ∧ I G.w G.b = 1/3 ∧ G.p = 5/9 := by
  refine ⟨model, ?_, ?_, ?_⟩
  · intro x y z
    change (face x y z : ℝ) = 0 ∨ (face x y z : ℝ) = 1
    exact_mod_cast Cyclic.bin x y z
  · simp (config := {decide := true}) [Model.b, Model.M, model, I, Fin.sum_univ_succ, arrow]; norm_num
  · simp (config := {decide := true}) [Model.p, model, I, Fin.sum_univ_succ, face]; norm_num

end
end GeneralizedFDF
