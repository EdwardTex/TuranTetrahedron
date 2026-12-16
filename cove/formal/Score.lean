import Moment

/-! Affine integer scores. A pair (a,b) stands for a + b*q. The row
contains the negatives of the two evaluations with denominators cleared.
This normalization sums all 7! permutations without a division by two. -/
noncomputable section
namespace Tide
abbrev ToInt (n : ℕ) := Kernel (Fin n) → ℤ
abbrev Score := Seven → ℤ × ℤ
def Score.row (s : Score) (G : Seven) : Row :=
  ⟨-(1000000000 * (s G).1 + 557248292 * (s G).2),
   -(1000000000 * (s G).1 + 1000000000 * (s G).2)⟩

def atQ (q : ℝ) : (ℤ × ℤ) →+ ℝ where
  toFun a := (a.1:ℝ) + q * a.2
  map_zero' := by simp
  map_add' := by intros; simp; ring

@[simp] theorem atQ_mk (q : ℝ) (a b : ℤ) : atQ q (a,b) = (a:ℝ) + q*b := rfl

theorem Score.clearing (s : Score) (G : Seven) (q : ℝ) :
    (s.row G).num - q * (s.row G).den =
      (1000000000 * (1000000000 - 557248292)) * atQ q (s G) := by
  simp only [Score.row,Row.num,Row.den,Int.cast_neg,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat]
  change _ = _ * (((s G).1:ℝ) + q * (s G).2)
  ring

def Score.Sound (s : Score) : Prop :=
  ∀ (V : Type) [Fintype V] (H : Kernel V), Free H → ∀ w ∈ stdSimplex ℝ V,
    Represents H w (avg w fun x : Draw 7 V => atQ (energy H w) (s (sample H x)))

theorem Score.Sound.decomposes {s : Score} (h : s.Sound) : Decomposes s.row := by
  intro n H hH w hw
  let c : ℝ := 1000000000 * (1000000000 - 557248292)
  obtain ⟨m,t,a,ha,he⟩ := (h _ H hH w hw).scale (a:=c) (by unfold c; norm_num)
  refine ⟨⟨m,t,a,ha,?_⟩⟩
  rw [← he]
  change (∑ x : Draw 7 (Fin n), wt w x * _) = _
  simp only [Score.clearing]
  exact avg_scale c (fun x => atQ (energy H w) (s (sample H x)))

theorem Score.Sound.sum {I : Type} [Fintype I] {s : I → Score}
    (hs : ∀ i, (s i).Sound) : Score.Sound (fun G => ∑ i, s i G) := by
  intro V inst H hH w hw
  simp only [map_sum]
  rw [avg_sum (fun i x => atQ (energy H w) (s i (sample H x)))]
  exact Represents.sum fun i => hs i V H hH w hw

theorem Score.Sound.scale {s : Score} (h : s.Sound) (b : ℕ) :
    Score.Sound (fun G => b • s G) := by
  intro V inst H hH w hw
  simp only [map_nsmul]
  simp only [nsmul_eq_mul]
  rw [avg_scale]
  exact (h V H hH w hw).scale (Nat.cast_nonneg _)

theorem Score.Sound.relabel {s : Score} (h : s.Sound) (p : Equiv.Perm (Fin 7)) :
    Score.Sound (fun G => s (sample G p)) := by
  intro V inst H hH w hw
  have k := h V H hH w hw
  rw [← avg_perm p] at k
  exact k

scoped instance perm7 : Fintype (Equiv.Perm (Fin 7)) :=
  Fintype.ofInjective (fun p : Equiv.Perm (Fin 7) => (p : Fin 7 → Fin 7))
    (fun _ _ h => Equiv.ext fun i => congrFun h i)

def symScore (s : Score) : Score := fun G => ∑ p : Equiv.Perm (Fin 7), s (sample G p)

theorem symScore_sound {s : Score} (h : s.Sound) : (symScore s).Sound :=
  Score.Sound.sum (s:=fun p G => s (sample G (p : Equiv.Perm (Fin 7)))) h.relabel

theorem symScore_invariant (s : Score) (G : Seven) (p : Equiv.Perm (Fin 7)) :
    symScore s (sample G p) = symScore s G :=
  Equiv.sum_comp (Equiv.mulLeft p) (fun r => s (sample G r))

theorem symScore_row_invariant (s : Score) (G : Seven) (p : Equiv.Perm (Fin 7)) :
    (symScore s).row (sample G p) = (symScore s).row G := by
  simp only [Score.row,symScore_invariant]
end Tide
