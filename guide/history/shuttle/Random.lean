import Cells
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
variable {V Y : Type} [Fintype V] [Fintype Y]
def sample (S : Sets V) (U W : V → Prop) (a c : V) :=
  z (chosen S W a ∧ ¬lost S U c)
lemma expected (m : Mass V) (S : Sets V) (U W : V → Prop) (a : V) :
    av m (sample S U W a) = net m S U W a := by
  unfold net sample
  by_cases h : chosen S W a
  · simp only [h,true_and,z_yes,one_mul,mark,m.comp]
  · simp only [h,false_and,z_no,const,zero_mul,not_false_eq_true]

/-- The same c is used in both factors. -/
theorem witness (m : Mass V) (T S S' : Sets V) (U U' W : V → Prop) (a : V)
    (h : ∀ x, (T.A x → S.A x → S'.A x → False) ∧
                 (T.C x → S.C x → S'.C x → False)) :
    av m (fun c => sample S U W a c * sample S' U' W a c) ≤ charge m T U U' a := by
  unfold charge
  rw [←m.comp,←mark,←left]
  apply mono
  intro c
  unfold sample
  by_cases f : (chosen S W a ∧ ¬lost S U c) ∧ (chosen S' W a ∧ ¬lost S' U' c)
  · have p : ¬T.A a := fun t => (h a).1 t f.1.1.2 f.2.1.2
    have r : ¬joint T U U' c := by
      rintro ⟨t,u,v⟩
      exact (h c).2 t (by by_contra! w; exact f.1.2 ⟨u,w⟩)
        (by by_contra! w; exact f.2.2 ⟨v,w⟩)
    rw [z_yes p,z_yes r,z_yes f.1,z_yes f.2]
  · have n := mul_nonneg (zn (¬T.A a)) (zn (¬joint T U U' c))
    rcases not_and_or.mp f with l|l <;> rw [z_no l] <;> simpa only [zero_mul,mul_zero] using n

theorem averageCost (m : Mass V) (n : Mass Y)
    (T : Y → Y → Sets V) (S : Y → Sets V) (U : Y → V → Prop)
    (W : V → Prop) (H : Y → Y → Prop) (a : V)
    (h : ∀ b d, H b d → ∀ i,
        ((T b d).A i → (S b).A i → (S d).A i → False) ∧
        ((T b d).C i → (S b).C i → (S d).C i → False)) :
    (av n (fun b => net m (S b) (U b) W a))^2 ≤ gap n H +
      av n (fun b => av n fun d => charge m (T b d) (U b) (U d) a) := by
  let L := fun b => sample (S b) (U b) W a
  have exp : av n (fun b => net m (S b) (U b) W a) =
      av m (fun c => av n fun b => L b c) := by
    rw [←flip n m L]
    apply cong; intro b; exact (expected m _ _ _ _).symm
  rw [exp]
  apply le_trans (square m _)
  rw [←convSq m n L]
  unfold gap
  rw [←plus]
  apply mono
  intro b
  rw [←plus]
  apply mono
  intro d
  by_cases p : H b d
  · rw [z_no (not_not.mpr p),zero_add]
    exact witness m (T b d) (S b) (S d) (U b) (U d) W a (h b d p)
  · rw [z_yes p]
    apply le_trans (b:=1)
    · apply bound
      intro c
      unfold L sample
      exact mul_le_one₀ (zu _) (zn _) (zu _)
    · exact le_add_of_nonneg_right (mul_nonneg (zn _) (sub_nonneg.mpr (m.ub _)))
#print axioms averageCost
