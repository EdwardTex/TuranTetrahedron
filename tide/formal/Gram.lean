import Score

/-! One coordinate of a Gram factor, with arbitrary root count and number
of fresh positions. A six-position term can ignore the first root. -/
noncomputable section
namespace Tide

def gramPiece (r k : ℕ) (f : ToInt (r+k)) (G : Kernel (Fin (r+(k+k)))) : ℤ × ℤ :=
  let roots : Fin r → Fin (r+(k+k)) := Fin.castAdd (k+k)
  let u : Fin k → Fin (r+(k+k)) := fun i => Fin.natAdd r (Fin.castAdd k i)
  let v : Fin k → Fin (r+(k+k)) := fun i => Fin.natAdd r (Fin.natAdd k i)
  (f (sample G (Fin.append roots u)) * f (sample G (Fin.append roots v)),0)

variable {V : Type} {r k : ℕ}
theorem sample_comp {U W : Type} (H : Kernel V) (x : U → V) (y : W → U) :
    sample (sample H x) y = sample H (x ∘ y) := rfl

theorem append_map {U : Type} (a : Fin r → U) (b : Fin k → U) (h : U → V) :
    h ∘ Fin.append a b = Fin.append (h ∘ a) (h ∘ b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

theorem gram_value (H : Kernel V) (q : ℝ) (f : ToInt (r+k))
    (z : Draw r V) (x y : Draw k V) :
    atQ q (gramPiece r k f (sample H (Fin.append z (Fin.append x y)))) =
      (f (sample H (Fin.append z x)):ℝ) * f (sample H (Fin.append z y)) := by
  simp only [gramPiece, sample_comp, append_map, atQ_mk, Int.cast_mul,
    Int.cast_zero, mul_zero, add_zero]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

theorem gram_rep [Fintype V] (H : Kernel V) {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V)
    (r k : ℕ) (f : ToInt (r+k)) :
    Represents H w (avg w fun x => atQ (energy H w) (gramPiece r k f (sample H x))) := by
  rw [avg_split r (k+k)]
  apply Represents.avg hw
  intro z
  rw [avg_split k k]
  simp only [gram_value]
  rw [avg_product (fun x : Draw k V => (f (sample H (Fin.append z x)):ℝ))]
  exact rep_square hw _
end Tide
