import Average

/-! The ordered moment identities behind signed equalities, the quadratic
test, the filter test, and the independent-triple replacement. -/
noncomputable section
namespace Tide
variable {V : Type} [Fintype V] {H : Kernel V} {w : V → ℝ}

def triple (w : V → ℝ) (f : V → V → V → ℝ) :=
  ∑ i, ∑ j, ∑ k, w i * w j * w k * f i j k

theorem avg_triple (f : V → V → V → ℝ) :
    avg w (fun x : Draw 3 V => f (x 0) (x 1) (x 2)) = triple w f := by
  rw [avg_three]
  rfl

theorem triple_cycle (f : V → V → V → ℝ) :
    triple w f = triple w (fun i j k => f j k i) := by
  unfold triple
  rw [Finset.sum_comm (f:=fun i j => ∑ k, w i * w j * w k * f j k i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f:=fun j k => w j * w i * w k * f i k j)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem triple_energy : triple w H = energy H w := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem triple_symm (f : V → V → V → ℝ) :
    triple w f = triple w (fun i j k => (f i j k + f j k i + f k i j)/3) := by
  have a := triple_cycle (w:=w) f
  have b := triple_cycle (w:=w) (fun i j k => f j k i)
  calc
    _ = (1/3:ℝ) * (triple w f + triple w (fun i j k => f j k i) +
         triple w (fun i j k => f k i j)) := by rw [← b, ← a]; ring
    _ = _ := by
      simp only [triple, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring

theorem triple_first (h : Free H) (f : V → ℝ) :
    triple w (fun i j k => H i j k * f i) = first H w f := by
  rw [triple_symm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [← h.rotate j k i, ← h.rotate i j k]
  ring

theorem triple_second (h : Free H) (f : V → ℝ) :
    triple w (fun i j k => H i j k * (f i * f j)) = second H w f := by
  rw [triple_symm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [← h.rotate j k i, ← h.rotate i j k]
  ring

theorem triple_factor (f g h : V → ℝ) :
    triple w (fun i j k => f i * g j * h k) = mass (w*f) * mass (w*g) * mass (w*h) := by
  rw [mul_assoc]
  simp only [triple,mass,Pi.mul_apply, Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem triple_diff (f : V → V → V → ℝ) :
    triple w (fun i j k => (energy H w - H i j k) * f i j k) =
      energy H w * triple w f - triple w (fun i j k => H i j k * f i j k) := by
  simp only [triple,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem rep_linear (h : Free H) (hw : w ∈ stdSimplex ℝ V) (f : V → ℝ) :
    Represents H w (triple w (fun i j k => (H i j k - energy H w) * f i)) := by
  have a := triple_factor (w:=w) f 1 1
  simp only [Pi.one_apply,mul_one] at a
  have b := triple_diff (H:=H) (w:=w) (fun i _ _ => f i)
  rw [triple_first h,a, show mass w = 1 from hw.2, mul_one, mul_one] at b
  have e := Represents.single (H:=H) (w:=w) (Term.linear f 1)
  simp only [Term.eval,one_mul] at e
  simp only [show ∀ i j k, H i j k - energy H w = -(energy H w - H i j k) from fun i j k => (neg_sub _ _).symm, neg_mul]
  simp only [triple,mul_neg,Finset.sum_neg_distrib] at *
  rw [b,neg_sub]
  exact e

theorem rep_curvature (h : Free H) (hw : w ∈ stdSimplex ℝ V) (f : V → ℝ) :
    Represents H w (triple w (fun i j k => (energy H w - H i j k) * (f i * f j))) := by
  have a := triple_factor (w:=w) f f 1
  simp only [Pi.one_apply,mul_one] at a
  have b := triple_diff (H:=H) (w:=w) (fun i j _ => f i * f j)
  rw [triple_second h,a, show mass w = 1 from hw.2, mul_one, ← pow_two] at b
  rw [b]
  exact Represents.single (Term.curvature f)

theorem rep_selector (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Represents H w (triple w (fun i j k => (energy H w - H i j k) * (f i * f j * f k))) := by
  have a : triple w (fun i j k => H i j k * (f i*f j*f k)) = energy H (w*f) := by
    simp only [triple,energy,Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  have b := triple_diff (H:=H) (w:=w) (fun i j k => f i * f j * f k)
  rw [a,triple_factor, ← pow_two, ← pow_succ] at b
  rw [b]
  exact Represents.single (Term.selector f hf)

theorem triple_diff_const (hw : w ∈ stdSimplex ℝ V) (c : ℝ) :
    triple w (fun i j k => (energy H w - H i j k) * c) = 0 := by
  have h := triple_diff (H:=H) (w:=w) (fun _ _ _ => c)
  rw [← avg_triple (fun _ _ _ => c), avg_const hw] at h
  have e : triple w (fun i j k => H i j k * c) = triple w H * c := by
    simp only [triple, Finset.sum_mul, mul_assoc]
  rw [h,e,triple_energy,sub_self]
end Tide
