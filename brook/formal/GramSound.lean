import MatrixSound
import Packet
namespace Tide
noncomputable section
open Fast Packet
set_option maxHeartbeats 85000

def cash : ℤ →+ ℤ × ℤ where
  toFun x := (x,0)
  map_zero' := rfl
  map_add' := by intro x y; simp
def deb (G : Seven) : ℤ →+ ℤ × ℤ where
  toFun := loss G
  map_zero' := by simp [loss]
  map_add' := by intro x y; simp [loss,mul_add]

def view {n : ℕ} (p : Fin n → Fin 7) (G : Seven) := mask (sample G p)

def flex0 (c : Config) : Score := fun G =>
  cash ((matrix c).get (view ![1,2,3] G) (view ![4,5,6] G))

theorem flex0_sound (c : Config) : (flex0 c).Sound := by
  unfold flex0
  refine matrix_sound c (view ![1,2,3]) (view ![4,5,6]) (fun _ => cash) ?_
  intro f
  have h := (Atom.gram1 (fun G => f (mask (sample G (Fin.succ : Fin 3 → Fin 4))))).sound
  have e : (Atom.gram1 (fun G => f (mask (sample G (Fin.succ : Fin 3 → Fin 4))))).score =
      (fun G => cash (f (view ![1,2,3] G) * f (view ![4,5,6] G))) := by
    funext G
    simp only [Atom.score, gramPiece, sample_comp, view]
    have ex : (Fin.append (Fin.castAdd 6 : Fin 1 → Fin 7) (fun i : Fin 3 => Fin.natAdd 1 (Fin.castAdd 3 i))) ∘ (Fin.succ : Fin 3 → Fin 4) = ![1,2,3] := by funext i; fin_cases i <;> rfl
    have ey : (Fin.append (Fin.castAdd 6 : Fin 1 → Fin 7) (fun i : Fin 3 => Fin.natAdd 1 (Fin.natAdd 3 i))) ∘ (Fin.succ : Fin 3 → Fin 4) = ![4,5,6] := by funext i; fin_cases i <;> rfl
    rw [ex, ey]
    rfl
  rw [e] at h
  exact h

def flex1 (c : Config) : Score := fun G =>
  cash ((matrix c).get (view ![1,2,3,4] G) (view ![1,2,5,6] G))

theorem flex1_sound (c : Config) : (flex1 c).Sound := by
  unfold flex1
  refine matrix_sound c (view ![1,2,3,4]) (view ![1,2,5,6]) (fun _ => cash) ?_
  intro f
  have h := (Atom.gram3 (fun G => f (mask (sample G (Fin.succ : Fin 4 → Fin 5))))).sound
  have e : (Atom.gram3 (fun G => f (mask (sample G (Fin.succ : Fin 4 → Fin 5))))).score =
      (fun G => cash (f (view ![1,2,3,4] G) * f (view ![1,2,5,6] G))) := by
    funext G
    simp only [Atom.score, gramPiece, sample_comp, view]
    have ex : (Fin.append (Fin.castAdd 4 : Fin 3 → Fin 7) (fun i : Fin 2 => Fin.natAdd 3 (Fin.castAdd 2 i))) ∘ (Fin.succ : Fin 4 → Fin 5) = ![1,2,3,4] := by funext i; fin_cases i <;> rfl
    have ey : (Fin.append (Fin.castAdd 4 : Fin 3 → Fin 7) (fun i : Fin 2 => Fin.natAdd 3 (Fin.natAdd 2 i))) ∘ (Fin.succ : Fin 4 → Fin 5) = ![1,2,5,6] := by funext i; fin_cases i <;> rfl
    rw [ex, ey]
    rfl
  rw [e] at h
  exact h

def flex2 (c : Config) : Score := fun G =>
  cash ((matrix c).get (view ![1,2,3,4,5] G) (view ![1,2,3,4,6] G))

theorem flex2_sound (c : Config) : (flex2 c).Sound := by
  unfold flex2
  refine matrix_sound c (view ![1,2,3,4,5]) (view ![1,2,3,4,6]) (fun _ => cash) ?_
  intro f
  have h := (Atom.gram5 (fun G => f (mask (sample G (Fin.succ : Fin 5 → Fin 6))))).sound
  have e : (Atom.gram5 (fun G => f (mask (sample G (Fin.succ : Fin 5 → Fin 6))))).score =
      (fun G => cash (f (view ![1,2,3,4,5] G) * f (view ![1,2,3,4,6] G))) := by
    funext G
    simp only [Atom.score, gramPiece, sample_comp, view]
    have ex : (Fin.append (Fin.castAdd 2 : Fin 5 → Fin 7) (fun i : Fin 1 => Fin.natAdd 5 (Fin.castAdd 1 i))) ∘ (Fin.succ : Fin 5 → Fin 6) = ![1,2,3,4,5] := by funext i; fin_cases i <;> rfl
    have ey : (Fin.append (Fin.castAdd 2 : Fin 5 → Fin 7) (fun i : Fin 1 => Fin.natAdd 5 (Fin.natAdd 1 i))) ∘ (Fin.succ : Fin 5 → Fin 6) = ![1,2,3,4,6] := by funext i; fin_cases i <;> rfl
    rw [ex, ey]
    rfl
  rw [e] at h
  exact h

def flex3 (c : Config) : Score := fun G =>
  cash ((matrix c).get (view ![0,1,2,3] G) (view ![0,4,5,6] G))

theorem flex3_sound (c : Config) : (flex3 c).Sound := by
  unfold flex3
  refine matrix_sound c (view ![0,1,2,3]) (view ![0,4,5,6]) (fun _ => cash) ?_
  intro f
  have h := (Atom.gram1 (fun G => f (mask G))).sound
  have e : (Atom.gram1 (fun G => f (mask G))).score =
      (fun G => cash (f (view ![0,1,2,3] G) * f (view ![0,4,5,6] G))) := by
    funext G
    simp only [Atom.score, gramPiece, sample_comp, view]
    have ex : (Fin.append (Fin.castAdd 6 : Fin 1 → Fin 7) (fun i : Fin 3 => Fin.natAdd 1 (Fin.castAdd 3 i))) = ![0,1,2,3] := by funext i; fin_cases i <;> rfl
    have ey : (Fin.append (Fin.castAdd 6 : Fin 1 → Fin 7) (fun i : Fin 3 => Fin.natAdd 1 (Fin.natAdd 3 i))) = ![0,4,5,6] := by funext i; fin_cases i <;> rfl
    rw [ex, ey]
    rfl
  rw [e] at h
  exact h

def flex4 (c : Config) : Score := fun G =>
  cash ((matrix c).get (view ![0,1,2,3,4] G) (view ![0,1,2,5,6] G))

theorem flex4_sound (c : Config) : (flex4 c).Sound := by
  unfold flex4
  refine matrix_sound c (view ![0,1,2,3,4]) (view ![0,1,2,5,6]) (fun _ => cash) ?_
  intro f
  have h := (Atom.gram3 (fun G => f (mask G))).sound
  have e : (Atom.gram3 (fun G => f (mask G))).score =
      (fun G => cash (f (view ![0,1,2,3,4] G) * f (view ![0,1,2,5,6] G))) := by
    funext G
    simp only [Atom.score, gramPiece, sample_comp, view]
    have ex : (Fin.append (Fin.castAdd 4 : Fin 3 → Fin 7) (fun i : Fin 2 => Fin.natAdd 3 (Fin.castAdd 2 i))) = ![0,1,2,3,4] := by funext i; fin_cases i <;> rfl
    have ey : (Fin.append (Fin.castAdd 4 : Fin 3 → Fin 7) (fun i : Fin 2 => Fin.natAdd 3 (Fin.natAdd 2 i))) = ![0,1,2,5,6] := by funext i; fin_cases i <;> rfl
    rw [ex, ey]
    rfl
  rw [e] at h
  exact h

def flex5 (c : Config) : Score := fun G =>
  cash ((matrix c).get (view ![0,1,2,3,4,5] G) (view ![0,1,2,3,4,6] G))

theorem flex5_sound (c : Config) : (flex5 c).Sound := by
  unfold flex5
  refine matrix_sound c (view ![0,1,2,3,4,5]) (view ![0,1,2,3,4,6]) (fun _ => cash) ?_
  intro f
  have h := (Atom.gram5 (fun G => f (mask G))).sound
  have e : (Atom.gram5 (fun G => f (mask G))).score =
      (fun G => cash (f (view ![0,1,2,3,4,5] G) * f (view ![0,1,2,3,4,6] G))) := by
    funext G
    simp only [Atom.score, gramPiece, sample_comp, view]
    have ex : (Fin.append (Fin.castAdd 2 : Fin 5 → Fin 7) (fun i : Fin 1 => Fin.natAdd 5 (Fin.castAdd 1 i))) = ![0,1,2,3,4,5] := by funext i; fin_cases i <;> rfl
    have ey : (Fin.append (Fin.castAdd 2 : Fin 5 → Fin 7) (fun i : Fin 1 => Fin.natAdd 5 (Fin.natAdd 1 i))) = ![0,1,2,3,4,6] := by funext i; fin_cases i <;> rfl
    rw [ex, ey]
    rfl
  rw [e] at h
  exact h

def flex6 (c : Config) : Score := fun G =>
  deb G ((matrix c).get ((fun G => mask (extension G 0)) G) ((fun G => mask (extension G 1)) G))

theorem flex6_sound (c : Config) : (flex6 c).Sound := by
  unfold flex6
  refine matrix_sound c ((fun G => mask (extension G 0))) ((fun G => mask (extension G 1))) deb ?_
  intro f
  have h := (Atom.curvature (fun G => f (mask G))).sound
  exact h

def proofBlock0 (s : String) := flex0 (cfg0 s)
theorem proofBlock0_sound (s : String) : (proofBlock0 s).Sound :=
  flex0_sound (cfg0 s)

def proofBlock1 (s : String) := flex1 (cfg1 s)
theorem proofBlock1_sound (s : String) : (proofBlock1 s).Sound :=
  flex1_sound (cfg1 s)

def proofBlock2 (s : String) := flex2 (cfg2 s)
theorem proofBlock2_sound (s : String) : (proofBlock2 s).Sound :=
  flex2_sound (cfg2 s)

def proofBlock3 (s : String) := flex3 (cfg3 s)
theorem proofBlock3_sound (s : String) : (proofBlock3 s).Sound :=
  flex3_sound (cfg3 s)

def proofBlock4 (s : String) := flex4 (cfg4 s)
theorem proofBlock4_sound (s : String) : (proofBlock4 s).Sound :=
  flex4_sound (cfg4 s)

def proofBlock5 (s : String) := flex5 (cfg5 s)
theorem proofBlock5_sound (s : String) : (proofBlock5 s).Sound :=
  flex5_sound (cfg5 s)

def proofBlock6 (s : String) := flex6 (cfg6 s)
theorem proofBlock6_sound (s : String) : (proofBlock6 s).Sound :=
  flex6_sound (cfg6 s)

end
end Tide
