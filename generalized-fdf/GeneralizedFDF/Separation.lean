import GeneralizedFDF.Model

namespace GeneralizedFDF

noncomputable section

namespace Model
variable {V : Type} [Fintype V] (G : Model V)

/-- The table retains every triple having neither an isolated position nor a source. -/
def Full := ∀ x y z,
    (G.M x y = 1 ∧ G.M x z = 1) ∨ (G.M y z = 1 ∧ G.M y x = 1) ∨
    (G.M z x = 1 ∧ G.M z y = 1) ∨ (G.arc x y = 1 ∧ G.arc x z = 1) ∨
    (G.arc y z = 1 ∧ G.arc y x = 1) ∨ (G.arc z x = 1 ∧ G.arc z y = 1) ∨
    G.H x y z = 1

lemma forced {x y : V} (h : G.H x x y = 1) : G.arc x y = 1 := by
  have hx : G.arc x x = 0 := by rcases G.trich x x with a|a|a <;> linarith
  rcases G.trich x y with a|a|a
  · exact a.1
  · linarith [G.source y x x a.2 a.2,G.cyc y x x]
  · linarith [G.isolated x x y hx hx a.1 a.2]

end Model

namespace Five

def arrow (x y : Fin 5) : ℕ :=
  match x.val,y.val with
  | 0,1 | 1,2 | 2,3 | 3,0 | 1,4 | 4,3 => 1
  | _,_ => 0

/-- Distinct retained triples are 012, 013, 023 and 134.
The product encodes their unordered labels after adding one. -/
def face (x y z : Fin 5) : ℕ :=
  if x = y then arrow x z else if y = z then arrow y x else if z = x then arrow z y else
  match (x.val+1)*(y.val+1)*(z.val+1) with
  | 6 | 8 | 12 | 40 => 1
  | _ => 0

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
private lemma trich : ∀ (x y : Fin 5),
    (arrow x y = 1 ∧ arrow y x = 0) ∨ (arrow x y = 0 ∧ arrow y x = 1) ∨
    (arrow x y = 0 ∧ arrow y x = 0) := by decide +kernel

private lemma bin : ∀ (x y z : Fin 5), face x y z = 0 ∨ face x y z = 1 := by decide +kernel
private lemma swap : ∀ (x y z : Fin 5), face x y z = face y x z := by decide +kernel
private lemma cyc : ∀ (x y z : Fin 5), face x y z = face y z x := by decide +kernel

private lemma source : ∀ (x y z : Fin 5), arrow x y = 1 → arrow x z = 1 →
    face x y z = 0 := by decide +kernel

private lemma isolated : ∀ (x y z : Fin 5), arrow x y = 0 → arrow y x = 0 →
    arrow x z = 0 → arrow z x = 0 → face x y z = 0 := by decide +kernel

private lemma free : ∀ (x y z t : Fin 5), face x y z + face y z t +
    face z t x + face t x y ≤ 3 := by decide +kernel

def model : Model (Fin 5) where
  w _ := 1/5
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

end Five

open Five

/-- Even on the same five weighted types, the retained faces need not be
contained in any full tetrahedron-free table. Repeated types are essential
to the statement of this witness. -/
theorem separation : ∃ G : Model (Fin 5), G.Binary ∧ (∀ x, G.w x = 1/5) ∧
    ¬ ∃ F : Model (Fin 5), F.Full ∧ ∀ x y z, G.H x y z ≤ F.H x y z := by
  refine ⟨model, ?_, fun _ => rfl, ?_⟩
  · intro x y z
    change (face x y z : ℝ) = 0 ∨ (face x y z : ℝ) = 1
    exact_mod_cast Five.bin x y z
  rintro ⟨F,full,cover⟩
  have keep (x y z : Fin 5) (h : face x y z = 1) : F.H x y z = 1 := by
    have k : (face x y z : ℝ) ≤ F.H x y z := cover x y z
    rw [h, Nat.cast_one] at k
    exact le_antisymm (F.bounds x y z).2 k
  have a12 := F.forced (keep 1 1 2 rfl)
  have a23 := F.forced (keep 2 2 3 rfl)
  have a14 := F.forced (keep 1 1 4 rfl)
  have a30 := F.forced (keep 3 3 0 rfl)
  have h13 : F.arc 1 3 ≠ 1 := fun e => by
    linarith [F.source 1 3 4 e a14,keep 1 3 4 rfl]
  have h31 : F.arc 3 1 ≠ 1 := fun e => by
    linarith [F.source 3 1 0 e a30,keep 3 1 0 rfl]
  have h21 : F.arc 2 1 ≠ 1 := by
    intro e
    rcases F.trich 1 2 with a|a|a <;> linarith
  have h := full 1 2 3
  unfold Model.M at h
  rcases h with h|h|h|h|h|h|h
  · linarith [F.arc_nonneg 2 1]
  · linarith [F.arc_nonneg 3 2]
  · linarith [F.arc_nonneg 3 2]
  · exact h13 h.2
  · exact h21 h.2
  · exact h31 h.1
  · linarith [F.free 0 1 2 3,keep 0 1 2 rfl,keep 2 3 0 rfl,keep 3 0 1 rfl]

end
end GeneralizedFDF
