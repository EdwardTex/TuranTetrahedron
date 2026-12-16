import Gram

/-!
The seven-position score grammar. Linear and independent pieces can be
paired to make a degree difference against a disjoint triple. A signed
factor may include any multiplier. Selector factors have natural values.
-/
noncomputable section
namespace Tide

def bit (x : ℝ) : ℤ := if x = 1 then 1 else 0

theorem cast_bit {V : Type} {H : Kernel V} (h : Free H) (i j k : V) :
    (bit (H i j k):ℝ) = H i j k := by
  rcases h.bit i j k with e|e <;> simp [e,bit]

def finalFace (G : Seven) :=
  bit (G (Fin.natAdd 4 (0 : Fin 3)) (Fin.natAdd 4 (1 : Fin 3)) (Fin.natAdd 4 (2 : Fin 3)))
def roots (G : Seven) : Kernel (Fin 4) := sample G (Fin.castAdd 3)
def extension (G : Seven) (i : Fin 3) : Kernel (Fin 5) :=
  sample G (Fin.append (Fin.castAdd 3 : Fin 4 → Fin 7) (fun _ : Fin 1 => Fin.natAdd 4 i))

def loss (G : Seven) (m : ℤ) : ℤ × ℤ := (-finalFace G * m,m)
def gain (G : Seven) (m : ℤ) : ℤ × ℤ := (finalFace G * m,-m)

inductive Atom where
  | edge
  | gram1 (f : ToInt 4)
  | gram3 (f : ToInt 5)
  | gram5 (f : ToInt 6)
  | linear (f : ToInt 5)
  | independent (f : ToInt 4)
  | curvature (f : ToInt 5)
  | selector (f : Kernel (Fin 5) → ℕ)

def Atom.score : Atom → Score
  | .edge => fun G => gain G 1
  | .gram1 f => gramPiece 1 3 f
  | .gram3 f => gramPiece 3 2 f
  | .gram5 f => gramPiece 5 1 f
  | .linear f => fun G => gain G (f (extension G 0))
  | .independent f => fun G => loss G (f (roots G))
  | .curvature f => fun G => loss G (f (extension G 0) * f (extension G 1))
  | .selector f => fun G => loss G ((f (extension G 0):ℤ) * f (extension G 1) * f (extension G 2))

section
variable {V : Type} {H : Kernel V} (z : Draw 4 V) (x : Draw 3 V)

theorem roots_value : roots (sample H (Fin.append z x)) = sample H z := by
  simp only [roots, sample_comp, Function.comp_def, Fin.append_left]

theorem extension_value (i : Fin 3) :
    extension (sample H (Fin.append z x)) i =
      sample H (Fin.append z (fun _ : Fin 1 => x i)) := by
  rw [extension, sample_comp, append_map (r:=4) (k:=1)]
  simp only [Function.comp_def, Fin.append_left, Fin.append_right]

theorem loss_value (h : Free H) (q : ℝ) (m : ℤ) :
    atQ q (loss (sample H (Fin.append z x)) m) = (q-H (x 0) (x 1) (x 2)) * m := by
  simp only [loss,atQ_mk,Int.cast_mul,Int.cast_neg,finalFace,sample,Fin.append_right,cast_bit h]
  ring

theorem gain_value (h : Free H) (q : ℝ) (m : ℤ) :
    atQ q (gain (sample H (Fin.append z x)) m) = (H (x 0) (x 1) (x 2)-q) * m := by
  simp only [gain,atQ_mk,Int.cast_mul,Int.cast_neg,finalFace,sample,Fin.append_right,cast_bit h]
  ring
end

theorem edge_sound : Atom.edge.score.Sound := by
  intro V inst H h w hw
  rw [avg_split 4 3]
  apply Represents.avg hw
  intro z
  simp only [Atom.score, gain_value _ _ h, Int.cast_one,mul_one, avg_sub,
    avg_const hw, avg_triple H, triple_energy,sub_self]
  exact Represents.zero

theorem linear_sound (f : ToInt 5) : (Atom.linear f).score.Sound := by
  intro V inst H h w hw
  rw [avg_split 4 3]
  apply Represents.avg hw
  intro z
  let g := fun i => (f (sample H (Fin.append z (fun _ : Fin 1 => i))):ℝ)
  simp only [Atom.score, gain_value _ _ h, extension_value]
  rw [avg_triple (fun i j k => (H i j k - energy H w) * g i)]
  exact rep_linear h hw g

theorem independent_sound (f : ToInt 4) : (Atom.independent f).score.Sound := by
  intro V inst H h w hw
  rw [avg_split 4 3]
  apply Represents.avg hw
  intro z
  simp only [Atom.score,loss_value _ _ h,roots_value]
  rw [avg_triple (fun i j k => (energy H w - H i j k) * (f (sample H z):ℝ)),
    triple_diff_const hw]
  exact Represents.zero

theorem curvature_sound (f : ToInt 5) : (Atom.curvature f).score.Sound := by
  intro V inst H h w hw
  rw [avg_split 4 3]
  apply Represents.avg hw
  intro z
  let g := fun i => (f (sample H (Fin.append z (fun _ : Fin 1 => i))):ℝ)
  simp only [Atom.score,loss_value _ _ h,extension_value,Int.cast_mul]
  rw [avg_triple (fun i j k => (energy H w - H i j k) * (g i * g j))]
  exact rep_curvature h hw g

theorem selector_sound (f : Kernel (Fin 5) → ℕ) : (Atom.selector f).score.Sound := by
  intro V inst H h w hw
  rw [avg_split 4 3]
  apply Represents.avg hw
  intro z
  let g := fun i => (f (sample H (Fin.append z (fun _ : Fin 1 => i))):ℝ)
  simp only [Atom.score,loss_value _ _ h,extension_value,Int.cast_mul,Int.cast_natCast]
  rw [avg_triple (fun i j k => (energy H w - H i j k) * (g i * g j * g k))]
  exact rep_selector g (fun _ => Nat.cast_nonneg _)

theorem Atom.sound (a : Atom) : a.score.Sound := by
  cases a with
  | edge => exact edge_sound
  | gram1 f => exact fun _ _ H _ _ hw => gram_rep H hw 1 3 f
  | gram3 f => exact fun _ _ H _ _ hw => gram_rep H hw 3 2 f
  | gram5 f => exact fun _ _ H _ _ hw => gram_rep H hw 5 1 f
  | linear f => exact linear_sound f
  | independent f => exact independent_sound f
  | curvature f => exact curvature_sound f
  | selector f => exact selector_sound f

variable {I : Type} [Fintype I]
def certificate (b : I → ℕ) (a : I → Atom) : Score :=
  symScore (fun G => ∑ i, b i • (a i).score G)

theorem certificate_decomposes (b : I → ℕ) (a : I → Atom) :
    Decomposes (Score.row (certificate b a)) :=
  (symScore_sound (Score.Sound.sum (s:=fun i G => b i • (a i).score G)
    (fun i => (a i).sound.scale (b i)))).decomposes

theorem certificate_invariant (b : I → ℕ) (a : I → Atom) (G : Seven)
    (p : Equiv.Perm (Fin 7)) :
    (certificate b a).row (sample G p) = (certificate b a).row G :=
  symScore_row_invariant _ G p

theorem tetrahedron_of_certificate (b : I → ℕ) (a : I → Atom)
    (p : Priced (Score.row (certificate b a))) (H : ∀ n : ℕ, Kernel (Fin n))
    (h : ∀ n, Free (H n)) (π : ℝ)
    (lim : Filter.Tendsto (fun n => density (H n)) Filter.atTop (nhds π)) : π ≤ U :=
  tetrahedron_of_rows p (certificate_decomposes b a) H h π lim

#print axioms certificate_decomposes
#print axioms certificate_invariant
#print axioms tetrahedron_of_certificate
end Tide
