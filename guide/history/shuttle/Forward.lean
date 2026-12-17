import Sector
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
variable {V Y : Type} [Fintype V] [Fintype Y]
variable (m : Mass V) (n : Mass Y)
lemma full (E : V → V → Prop) : area m E = 1-gap m E := by
  have h : area m E + gap m E = 1 := by
    unfold area gap
    rw [←plus]
    have e : ∀ i, av m (fun j => z (E i j))+av m (fun j => z (¬E i j)) = 1 := by
      intro i
      rw [mark,mark,m.comp]
      ring
    simp only [e,const]
  linarith
lemma ac (E : V → V → Prop) (U : V → Prop) (h : ∀ i j, E i j → ¬U j) :
    area m E = 1-m.vol U - cut m E U := by
  have t : ∀ i, av m (fun j => z (E i j)) + av m (fun j => z (¬U j ∧ ¬E i j)) = 1-m.vol U := by
    intro i
    rw [←plus,←m.comp,←mark]
    apply cong
    intro j
    have := h i j
    unfold z
    split_ifs <;> first | tauto | norm_num
  apply eq_sub_of_add_eq
  unfold area cut
  rw [←plus]
  simp only [t,const]
lemma star (E : V → V → Prop) (U : V → Prop) (h : ∀ i j, E i j → U i ∨ U j) :
    area m E ≤ 1-(1-m.vol U)^2 := by
  rw [full,sub_le_sub_iff_left,←m.comp,←mark,pow_two,←prod]
  apply mono
  intro i
  apply mono
  intro j
  have := h i j
  unfold z
  split_ifs <;> first | tauto | norm_num
lemma narrow (E : V → V → Prop) (U : V → Prop) (H : V → V → V → Prop)
    (onlyU : ∀ i v, E i v → U v)
    (price : ∀ v i j, E i v → E j v → ¬H v i j) :
    area m E ≤ av m (fun v => z (U v) * Real.sqrt (gap m (H v))) := by
  unfold area
  rw [flip m m]
  apply mono
  intro v
  by_cases p : U v
  · rw [z_yes p,one_mul]
    apply Real.le_sqrt_of_sq_le
    rw [pow_two,←prod]
    apply mono; intro i; apply mono; intro j
    have := price v i j
    unfold z
    split_ifs <;> first | tauto | norm_num
  · have w : ∀ i, ¬ E i v := fun i t => p (onlyU i v t)
    simp only [z_no p,zero_mul,z_no (w _),const,le_refl]

structure Front (P : Row V Y) where
  bb : Y → V → V → Prop
  bc : Y → V → V → Prop
  cc : Y → V → V → Prop
  H : V → V → V → Prop
  AC : ∀ y i j, P.g y i j → ¬P.U y j
  BC : ∀ y i j, bc y i j → P.U y j
  CC : ∀ y i j, cc y i j → P.U y i ∨ P.U y j
  bill : ∀ y v i j, bc y i v → bc y j v → ¬H v i j
variable {P : Row V Y} (J : Front P)
def xRoot (v : V) := Real.sqrt (gap m (J.H v))
def width (P : Row V Y) (y : Y) := m.vol (P.U y)
def rate (y : Y) := area m (J.bb y) + area m (J.cc y) +
    2*(area m (P.f y) + area m (P.g y) + area m (J.bc y))-5
def forward := av n (rate m J)
lemma frontBound :
    forward m n J ≤ 2*pair m (load n P.U) (xRoot m J) -
    rms n (width m P) - 2*av n (fun b => gap m (P.f b)) -
    2*av n (fun b => cut m (P.g b) (P.U b)) := by
  rw [←transpose]
  unfold rms width forward
  rw [←left,←minus,←left,←minus,←left,←minus]
  apply mono
  intro y
  have b : area m (J.bb y) ≤ 1 := bound m (fun i => bound m fun j => zu (J.bb y i j))
  have e := narrow m (J.bc y) (P.U y) J.H (J.BC y) (J.bill y)
  unfold rate xRoot
  linarith only [b,e,star m (J.cc y) (P.U y) (J.CC y),full m (P.f y),
    ac m (P.g y) (P.U y) (J.AC y)]
#print axioms frontBound
