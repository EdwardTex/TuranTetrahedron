import Pay
import Full
noncomputable section
namespace Loom
def feat (m : Mask) : Vec :=
  if h : gap m.val ≤ 6 ∧ index m.val < 777 then
    point (u ⟨index m.val,h.2⟩) (v ⟨index m.val,h.2⟩)
  else 0
lemma easy (q k : ℕ) (h : 30*q ≤ 100+13*k) : 0 ≤ pay q k := by
  have h' : 30*(q:ℝ) ≤ 100+13*(k:ℝ) := by exact_mod_cast h
  unfold pay
  linarith only [h',mul_le_mul_of_nonneg_right cBound (Nat.cast_nonneg (α:=ℝ) k)]
lemma realize (m : Mask) (hm : legal m.val = true) (hg : gap m.val ≤ 6) :
    ∃ i : N, i.val = index m.val ∧ tag i = m.val ∧ loss i = gap m.val := by
  obtain ⟨hl,ht⟩ := ((anyPack m).1 hm).2.2.2.2.2 hg
  let i : N := ⟨index m.val,hl⟩
  have hi : tag i = m.val := ht
  exact ⟨i,rfl,hi,(labels i).1.trans (congrArg gap hi)⟩
lemma small (m n : Mask) (s : V)
    (hm : legal m.val = true) (hn : legal n.val = true)
    (h : m.val &&& n.val &&& pairs s = 0)
    (a : gap m.val ≤ 6) (b : gap n.val ≤ 6) :
    dot (feat m) (feat n) ≤ 6*pay (card s) (gap m.val + gap n.val) := by
  obtain ⟨i,hi,ti,li⟩ := realize m hm a
  obtain ⟨j,hj,tj,lj⟩ := realize n hn b
  have cp := (anyPack ⟨m.val &&& n.val,lt_of_le_of_lt Nat.and_le_left m.isLt⟩).2 s h
  change card s ≤ cap (m.val &&& n.val) at cp
  by_cases both : i.val < 777 ∧ j.val < 777
  · let x : J := ⟨i.val,both.1⟩
    let y : J := ⟨j.val,both.2⟩
    have hpay := payment _ _ _ _ _ _ (cells x y)
    have xi : liftJ x = i := rfl
    have yj : liftJ y = j := rfl
    rw [xi,yj,ti,tj,li,lj] at hpay
    have f1 : feat m = point (u x) (v x) := by
      unfold feat
      rw [dif_pos (show gap m.val ≤ 6 ∧ index m.val < 777 from ⟨a,hi ▸ both.1⟩)]
      have eq : (⟨index m.val,by omega⟩ : J) = x := Fin.ext hi.symm
      rw [eq]
    have f2 : feat n = point (u y) (v y) := by
      unfold feat
      rw [dif_pos (show gap n.val ≤ 6 ∧ index n.val < 777 from ⟨b,hj ▸ both.2⟩)]
      have eq : (⟨index n.val,by omega⟩ : J) = y := Fin.ext hj.symm
      rw [eq]
    rw [f1,f2]
    refine hpay.trans ?_
    have hc : (card s:ℝ) ≤ cap (m.val &&& n.val) := by exact_mod_cast cp
    unfold pay
    linarith only [hc]
  · have hc := sparse i j (by omega)
    have hz : dot (feat m) (feat n) = 0 := by
      by_cases l : index m.val < 777
      · have x : ¬ (gap n.val ≤ 6 ∧ index n.val < 777) := by omega
        simp [dot,feat,x]
      · simp [dot,feat,l]
    rw [hz]
    apply mul_nonneg (by norm_num)
    apply easy
    simp only [cheap,li,lj,ti,tj] at hc
    split at hc
    · have := sizeBound s
      omega
    · simp at hc
      omega
lemma cell (m n : Mask) (s : V)
    (hm : legal m.val = true) (hn : legal n.val = true)
    (h : m.val &&& n.val &&& pairs s = 0) :
    dot (feat m) (feat n) ≤ 6*pay (card s) (gap m.val + gap n.val) := by
  by_cases both : gap m.val ≤ 6 ∧ gap n.val ≤ 6
  · exact small m n s hm hn h both.1 both.2
  have hz : dot (feat m) (feat n) = 0 := by
    by_cases l : gap m.val ≤ 6
    · have x : ¬ (gap n.val ≤ 6 ∧ index n.val < 777) := by omega
      simp [dot,feat,x]
    · simp [dot,feat,l]
  rw [hz]
  have := sizeBound s
  exact mul_nonneg (by norm_num) (easy _ _ (by omega))

variable {X : Type} [Fintype X]
theorem paired (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (m : X → Mask) (s : X → X → V) (hm : ∀ i, legal (m i).val = true)
    (hs : ∀ i j, (m i).val &&& (m j).val &&& pairs (s i j) = 0) :
    (∑ i, w i * ∑ j, w j * (card (s i j) : ℝ))/6 - 5/9 ≤
        2*C*((∑ i, w i * (gap (m i).val : ℝ))/36) :=
  aggregate w hw ht (fun i => feat (m i)) _ _ (fun i j =>
    cell (m i) (m j) (s i j) (hm i) (hm j) (hs i j))

theorem single (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (m : X → One.I) (s : X → X → One.W)
    (hs : ∀ i j, One.mask (m i) &&& One.mask (m j) &&& One.inside (s i j) = 0) :
    (∑ i, w i * ∑ j, w j * (One.num (s i j) : ℝ))/3 - 5/9 ≤
        C*((∑ i, w i * (One.cost (m i) : ℝ))/9) := by
  have ag := aggregate w hw ht (fun i => point (One.a (m i)) (One.b (m i)))
    (fun i j => 2*One.num (s i j)) (fun i => 2*One.cost (m i))
    (fun i j => payment _ _ _ _ _ _ (One.cells _ _ _ (hs i j)))
  push_cast at ag
  simp only [mul_left_comm (w _) 2,← Finset.mul_sum] at ag
  linarith only [ag]
#print axioms paired
#print axioms single
end Loom
