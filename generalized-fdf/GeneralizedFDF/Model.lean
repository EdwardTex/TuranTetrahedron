import GeneralizedFDF.Compensation

open Pivot Finset

namespace GeneralizedFDF

noncomputable section

/-- An orientation with missing pairs and a fractional symmetric face table.
All constraints apply to positions sampled with replacement. -/
structure Model (V : Type) [Fintype V] where
  w : V → ℝ
  hw : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  arc : V → V → ℝ
  trich : ∀ x y, (arc x y = 1 ∧ arc y x = 0) ∨ (arc x y = 0 ∧ arc y x = 1) ∨
    (arc x y = 0 ∧ arc y x = 0)
  H : V → V → V → ℝ
  bounds : ∀ x y z, 0 ≤ H x y z ∧ H x y z ≤ 1
  swap : ∀ x y z, H x y z = H y x z
  cyc : ∀ x y z, H x y z = H y z x
  source : ∀ x y z, arc x y = 1 → arc x z = 1 → H x y z = 0
  isolated : ∀ x y z, arc x y = 0 → arc y x = 0 → arc x z = 0 → arc z x = 0 →
    H x y z = 0
  free : ∀ x y z t, H x y z + H y z t + H z t x + H t x y ≤ 3

namespace Model
variable {V : Type} [Fintype V] (G : Model V)

def M (x y : V) := 1 - G.arc x y - G.arc y x
def b (x : V) := I G.w (G.M x)
def o (x : V) := I G.w (G.arc x)
def cut (x y z : V) := G.M x z * G.arc x y * G.arc y z * (1 - G.H x y z)
def D := I G.w fun x => I G.w fun y => I G.w (G.cut x y)
def p := I G.w fun x => I G.w fun y => I G.w (G.H x y)
def Binary := ∀ x y z, G.H x y z = 0 ∨ G.H x y z = 1

end Model

/-- The binary target. Its unrestricted version is a proposition, kept separate
from the theorems establishing special cases. -/
def Conjecture : Prop := ∀ (V : Type) [Fintype V] (G : Model V), G.Binary → G.p ≤ 5/9

namespace Model
variable {V : Type} [Fintype V] (G : Model V)

lemma arc_nonneg (x y : V) : 0 ≤ G.arc x y := by
  rcases G.trich x y with h|h|h <;> linarith

lemma arc_le_one (x y : V) : G.arc x y ≤ 1 := by
  rcases G.trich x y with h|h|h <;> linarith

lemma M_nonneg (x y : V) : 0 ≤ G.M x y := by
  unfold M
  rcases G.trich x y with h|h|h <;> linarith

lemma M_le_one (x y : V) : G.M x y ≤ 1 := by
  unfold M
  linarith [G.arc_nonneg x y,G.arc_nonneg y x]

lemma M_symm (x y : V) : G.M x y = G.M y x := by
  unfold M
  ring

lemma cut_nonneg (x y z : V) : 0 ≤ G.cut x y z :=
  mul_nonneg (mul_nonneg (mul_nonneg (G.M_nonneg x z) (G.arc_nonneg x y)) (G.arc_nonneg y z))
    (sub_nonneg.mpr (G.bounds x y z).2)

lemma D_nonneg : 0 ≤ G.D :=
  pos G.hw (fun x => pos G.hw (fun y => pos G.hw (G.cut_nonneg x y)))

lemma I_const (t : ℝ) : I G.w (fun _ => t) = t := by
  simp [I, ← sum_mul, G.total]

/-- A missing wedge with an arc across its ends. -/
def defect (x y z : V) := G.M x y * G.M x z * (1 - G.M y z)
def gap := I G.w fun x => I G.w fun y => I G.w (G.defect x y)

lemma gap_nonneg : 0 ≤ G.gap := by
  apply pos G.hw
  intro x
  apply pos G.hw
  intro y
  apply pos G.hw
  intro z
  exact mul_nonneg (mul_nonneg (G.M_nonneg x y) (G.M_nonneg x z))
    (sub_nonneg.mpr (G.M_le_one y z))

private def bill (x y z : V) :=
  G.H x y z + G.M x y * G.M x z + 2 * G.defect x y z +
    3 * (G.arc x y * G.arc x z) + 3 * (G.cut x y z + G.cut z y x)

/- In the cyclic sum, isolation contributes three in both the empty
and the one-arc cases. A missing induced directed path contributes
three times the missing fraction. -/
set_option maxHeartbeats 2000000 in
private lemma bill_bound (x y z : V) : G.bill x y z + G.bill y z x + G.bill z x y ≤ 3 := by
  have ax := G.source x y z
  have ay := G.source y z x
  have az := G.source z x y
  have ix := G.isolated x y z
  have iy := G.isolated y z x
  have iz := G.isolated z x y
  have h := (G.bounds x y z).2
  have h1 := (G.cyc x y z).symm
  have h2 := G.cyc z x y
  have h3 := (G.swap x y z).symm
  have h4 := (G.swap y z x).symm.trans h1
  have h5 := (G.swap z x y).symm.trans h2
  unfold bill cut defect M
  simp only [h1,h2,h3,h4,h5] at ay az iy iz ⊢
  rcases G.trich x y with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases G.trich y z with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
    rcases G.trich z x with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;>
    norm_num [a,b,c,d,e,f] at ax ay az ix iy iz ⊢ <;> linarith

private def E (f : V → V → V → ℝ) := I G.w fun x => I G.w fun y => I G.w (f x y)

private lemma E_cyc (f : V → V → V → ℝ) :
    G.E f = G.E (fun x y z => f y z x) := by
  unfold E
  rw [Icomm G.w G.w (fun x y => I G.w fun z => f y z x)]
  congr 1
  ext y
  exact Icomm G.w G.w (f y)

private lemma E_rev (f : V → V → V → ℝ) :
    G.E f = G.E (fun x y z => f z y x) := by
  rw [G.E_cyc]
  unfold E
  congr 1
  ext x
  exact Icomm G.w G.w (fun y z => f y z x)

private lemma E_add (f g : V → V → V → ℝ) :
    G.E (fun x y z => f x y z + g x y z) = G.E f + G.E g := by
  simp only [E,addI]

private lemma E_mul (f : V → V → V → ℝ) (c : ℝ) :
    G.E (fun x y z => c * f x y z) = c * G.E f := by
  simp only [E,mulI]

private lemma E_pair (f : V → V → ℝ) :
    G.E (fun x y z => f x y * f x z) = I G.w (fun x => (I G.w (f x))^2) := by
  unfold E
  congr 1
  ext x
  simp only [mulI]
  simp [I, ← mul_assoc, ← sum_mul, sq]

private lemma average_bill : G.E G.bill ≤ 1 := by
  have h : G.E (fun x y z => G.bill x y z + G.bill y z x + G.bill z x y) ≤
      G.E (fun _ _ _ => 3) :=
    mono G.hw (fun x => mono G.hw (fun y => mono G.hw (G.bill_bound x y)))
  have ht : G.E (fun _ _ _ => 3) = 3 := by simp only [E,G.I_const]
  rw [G.E_add,G.E_add,ht] at h
  linarith [G.E_cyc G.bill,G.E_cyc (fun x y z => G.bill y z x)]

/-- Expected missing mass and the two directed arc probabilities partition all pairs. -/
lemma incidence : I G.w G.b + 2 * I G.w G.o = 1 := by
  unfold b o M
  simp only [subI,G.I_const]
  linarith [Icomm G.w G.w G.arc]

/-- Count isolated positions, sources, retained faces, and the deleted
fraction of induced directed paths. -/
theorem counting :
    G.p + I G.w (fun x => G.b x ^ 2) + 2 * G.gap +
      3 * I G.w (fun x => G.o x ^ 2) + 6 * G.D ≤ 1 := by
  have h := G.average_bill
  unfold bill at h
  simp only [G.E_add,G.E_mul,G.E_pair] at h
  rw [← G.E_rev G.cut] at h
  change G.p + I G.w (fun x => G.b x ^ 2) + 2 * G.gap +
      3 * I G.w (fun x => G.o x ^ 2) + 3 * (G.D + G.D) ≤ 1 at h
  linarith

lemma centered :
    I G.w (fun x => (G.o x - 1/3)^2) =
    I G.w (fun x => G.o x ^ 2) - (2/3) * I G.w G.o + 1/9 := by
  have eq : (fun x => (G.o x - 1/3)^2) =
      (fun x => G.o x ^ 2 - (2/3) * G.o x + 1/9) := by
    ext x
    ring
  rw [eq,addI,subI,mulI,G.I_const]

theorem budget_with_gap :
    G.p ≤ 1/3 + I G.w (fun x => G.b x - G.b x ^ 2) -
      3 * I G.w (fun x => (G.o x - 1/3)^2) - 6 * G.D - 2 * G.gap := by
  rw [subI,G.centered]
  linarith [G.counting,G.incidence]

theorem budget :
    G.p ≤ 1/3 + I G.w (fun x => G.b x - G.b x ^ 2) -
      3 * I G.w (fun x => (G.o x - 1/3)^2) - 6 * G.D := by
  linarith [G.budget_with_gap,G.gap_nonneg]

lemma second_moment (f : V → ℝ) :
    I G.w f ^ 2 ≤ I G.w (fun x => f x ^ 2) := by
  let m := I G.w f
  have h : 0 ≤ I G.w (fun x => f x ^ 2 - (2*m) * f x + m^2) := by
    apply pos G.hw
    intro x
    nlinarith [sq_nonneg (f x - m)]
  rw [addI,subI,mulI,G.I_const] at h
  unfold m at h
  linarith

/-- A scalar bound retaining both the one-arc and the deletion losses. -/
theorem envelope :
    G.p ≤ 1 - (I G.w G.b)^2 - 3/4 * (1 - I G.w G.b)^2 - 6 * G.D - 2 * G.gap := by
  rw [show 1 - I G.w G.b = 2 * I G.w G.o by linarith [G.incidence]]
  linarith [G.counting,G.second_moment G.b,G.second_moment G.o]

/-- The probability that a sampled pair is adjacent is at least 2/3. -/
theorem dense (h : I G.w G.b ≤ 1/3) : G.p ≤ 5/9 := by
  linarith [G.envelope,G.D_nonneg,G.gap_nonneg,sq_nonneg (I G.w G.b - 1/3)]

end Model
end
end GeneralizedFDF
