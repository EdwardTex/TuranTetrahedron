import Avg
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
variable {V Y : Type} [Fintype V] [Fintype Y]
structure Sets (V : Type) where
  A : V → Prop
  B : V → Prop
  C : V → Prop
def size (m : Mass V) (S : Sets V) := m.vol S.A + m.vol S.B + m.vol S.C
def area (m : Mass V) (E : V → V → Prop) := av m (fun i => av m fun j => z (E i j))
def cut (m : Mass V) (E : V → V → Prop) (U : V → Prop) :=
  av m (fun i => av m fun j => z (¬U j ∧ ¬E i j))
def gap (m : Mass V) (E : V → V → Prop) := av m (fun i => av m fun j => z (¬ E i j))
def joint (S : Sets V) (U W : V → Prop) (c : V) := S.C c ∧ ¬U c ∧ ¬W c
def charge (m : Mass V) (S : Sets V) (U W : V → Prop) (a : V) :=
  z (¬S.A a)*(1-m.vol (joint S U W))
def lost (S : Sets V) (U : V → Prop) (c : V) := ¬U c ∧ ¬S.C c
def chosen (S : Sets V) (W : V → Prop) (a : V) := W a ∧ S.A a
def net (m : Mass V) (S : Sets V) (U W : V → Prop) (a : V) :=
  z (chosen S W a)*(1-m.vol (lost S U))
theorem rect (m : Mass V) (P Q : V → Prop) (f g : V → V → Prop)
    (h : ∀ i j, P i → Q j → f i j ∨ g i j) :
    m.vol P*m.vol Q ≤ area m f + area m g := by
  rw [←mark,←mark,←prod]
  unfold area
  rw [←plus]
  apply mono
  intro i
  rw [←plus]
  apply mono
  intro j
  have := h i j
  unfold z
  split_ifs <;> first | tauto | norm_num
theorem same (m : Mass V) (S : Sets V) (U W : V → Prop) (f g : V → V → Prop)
    (noB : ∀ b, ¬S.B b) (cap : ∀ c, S.C c → U c → W c → False)
    (ind : ∀ a c, S.A a → S.C c → f a c → g a c → False) :
    size m S - 1 ≤ m.vol U + m.vol W - 2*av m (fun i => z (U i)*z (W i))
       - av m (charge m S U W) + cut m f U + cut m g W := by
  have h := rect m S.A (joint S U W) (fun a c => ¬U c ∧ ¬f a c)
    (fun a c => ¬W c ∧ ¬g a c) (by
      rintro i j p ⟨q,u,v⟩
      have := ind i j p q
      tauto)
  change _ ≤ cut m f U + cut m g W at h
  have r : m.vol S.C ≤ m.vol U + m.vol W - 2*av m (fun i => z (U i)*z (W i)) +
      m.vol (joint S U W) := by
    rw [←mark,←mark,←mark,←mark,←plus,←left,←minus,←plus]
    apply mono
    intro i
    have := cap i
    unfold z joint
    split_ifs <;> first | tauto | norm_num
  have b : m.vol S.B = 0 := by simp [Mass.vol,noB]
  have a : av m (charge m S U W) = (1-m.vol S.A)*(1-m.vol (joint S U W)) := by
    unfold charge
    rw [right,mark,m.comp]
  unfold size
  rw [a,b]
  linarith only [h,r]
theorem mixed (m : Mass V) (S : Sets V) (U W : V → Prop) (f g : V → V → Prop)
    (cap : ∀ c, S.C c → ¬U c)
    (ind : ∀ a b, S.A a → S.B b → f a b → g b a → False) :
    size m S - 2 ≤ -m.vol U + av m (net m S U W) + gap m f + cut m g W := by
  have h := rect m (fun a => S.A a ∧ ¬W a) S.B (fun a b => ¬f a b)
    (fun a b => ¬W a ∧ ¬g b a) (by
      rintro i j ⟨p,u⟩ q
      have := ind i j p q
      tauto)
  unfold area at h
  rw [flip m m (fun a b => z (¬W a ∧ ¬g b a))] at h
  change _ ≤ gap m f + cut m g W at h
  have part := m.add (chosen S W) (fun a => S.A a ∧ ¬W a)
    (fun i c p => p.2 c.1)
  have pa : (fun i => chosen S W i ∨ (S.A i ∧ ¬W i)) = S.A := by
    funext i; apply propext; unfold chosen; tauto
  rw [pa] at part
  have pc : m.vol S.C + m.vol (lost S U) = 1-m.vol U := by
    rw [←m.add _ _ (fun i p q => q.2 p),←m.comp]
    congr 1
    funext i; apply propext; have := cap i; unfold lost; tauto
  have x := mul_nonneg (sub_nonneg.mpr (m.ub (fun a => S.A a ∧ ¬W a)))
      (sub_nonneg.mpr (m.ub S.B))
  have y := mul_nonneg (sub_nonneg.mpr (m.ub (chosen S W))) (m.nn (lost S U))
  unfold size net
  rw [right,mark]
  linarith only [h,x,y,part,pc]
#print axioms same
#print axioms mixed
