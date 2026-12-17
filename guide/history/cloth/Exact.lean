import Energy
import Sharp
namespace Cloth
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {m : Mass V} {e : ℝ} {A B C : Row m e}
def wide (A : Row m e) (i : V) := 11*e < A.s i
theorem support (I : Inside A) (J : Inside B) (K : Inside C)
    (P : Step A B) (Q : Step B C) (R : Step C A)
    (he : 0 ≤ e) (hs : e ≤ 1/1000) (hd : 2-e ≤ A.G+B.G+C.G)
    (X : V → Prop) (h : Shape P Q R X) (joint : common J Q)
    (hy : 300*e < m.vol (active R)) :
    (∀ i j, P.E i j → wide A i ∧ ¬bad Q R j) ∧
    (∀ i j, R.E i j → active R i) ∧
    (∀ i j, wide A i → wide A j → I.E i j → False) ∧
    (∀ i j, bad Q R i → bad Q R j → J.E i j → False) ∧
    (∀ i j, active R i → active R j → K.E i j → False) := by
  let Y := active R
  have bigT : ∀ i, big A i → 1-40*e ≤ A.t i := by
    intro i hi
    exact h.smallA.trans ((m.inc _ _ (by
      intro j hj
      unfold big at hi hj
      linarith)).trans (A.miss i))
  have ga : A.G ≤ m.vol Y + 40*e := by
    obtain ⟨i,hi⟩ := m.any (big A) (by linarith [h.smallA])
    have ri : A.r i ≤ m.vol Y := by rw [R.dst]; exact m.inc _ _ fun j ji => ⟨i,ji,hi⟩
    linarith [A.deg i,bigT i hi,A.su i]
  have gc : C.G ≤ 1-m.vol Y + 11*e := by
    obtain ⟨i,hi⟩ := m.any (active R) (by linarith)
    have v : m.vol Y ≤ C.t i := by
      refine (m.inc _ _ ?_).trans (C.miss i)
      intro j hj
      linarith [h.crossC i hi,h.crossC j hj]
    obtain ⟨j,ij,hj⟩ := hi
    unfold big at hj
    linarith [R.rgb i j ij,C.deg i,C.su i]
  have lowA : m.vol Y - 13*e ≤ A.G := by linarith [B.hall]
  have lowB : 1-53*e ≤ B.G := by linarith
  have rat : ∀ i, A.r i ≤ m.vol Y + 193*e := by
    intro i
    by_cases a : A.r i ≤ 193*e
    · linarith [m.nn Y]
    have w : A.r i ≤ m.vol Y := by
      rw [R.dst]
      apply m.inc
      intro j ji
      by_contra k
      linarith [h.sameC j k,R.rep j i ji]
    linarith
  have highA : ∀ i, wide A i → 1-246*e ≤ A.s i ∧ m.vol Y-53*e ≤ A.r i := by
    intro i hi
    unfold wide at hi
    have ht : 1-40*e ≤ A.t i := by
      exact h.smallA.trans ((m.inc _ _ (by
        intro j hj
        unfold big at hj
        linarith)).trans (A.miss i))
    constructor <;> linarith [A.deg i,A.su i,rat i]
  have inA : ∀ i, m.vol Y-53*e ≤ A.r i := by
    intro i
    by_cases a : wide A i
    · exact (highA i a).2
    unfold wide at a
    linarith [A.deg i,A.tl i]
  have highB : ∀ i, bad Q R i → 1-108*e ≤ B.s i := by
    intro i a
    linarith [B.deg i,B.tl i,h.cleanB i a]
  have normal : ∀ i, ¬bad Q R i → 1-326*e ≤ B.r i := by
    intro i a
    have v : B.s i ≤ 1-m.vol (active R) := by
      rw [Q.src]
      unfold out
      linarith [m.disjoint (Q.E i) (active R) (fun j ij b => a ⟨j,ij,b⟩)]
    by_cases p : X i
    · have xt : m.vol X ≤ B.t i := by
        have w : ∀ j, X j → ¬J.E i j := by
          intro j b ij
          have t := joint i j ij (fun k => ¬active R k) (h.crossB i p).1 (h.crossB j b).1
          rw [m.comp] at t
          linarith [((h.selectB i).mp p).2.2,(h.crossB i p).2,(h.crossB j b).2]
        have l := m.disjoint X (J.E i) w
        rw [←show out m J.E i = m.vol (J.E i) from rfl,J.src] at l
        linarith
      linarith [h.lo,B.deg i]
    · have k : ¬ (0 < B.s i ∧ 273*e < 1-m.vol (active R)) :=
        fun f => p ((h.selectB i).mpr ⟨a,f⟩)
      by_cases b : 0 < B.s i
      · have := not_lt.mp (fun u => k ⟨b,u⟩)
        linarith [B.deg i,B.tl i]
      · linarith [B.deg i,B.tl i]
  change 300*e < m.vol Y at hy
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j ij
    have v : ¬bad Q R j := by
      intro b
      linarith [P.rgb i j ij,highB j b,inA i]
    refine ⟨?_,v⟩
    unfold wide
    linarith [rat i,A.deg i,P.rep i j ij,normal j v]
  · intro i j ij
    by_contra k
    linarith [R.rep i j ij,h.sameC i k,inA j]
  · intro i j a b ij
    linarith [I.low i j ij,(highA i a).1,(highA j b).1]
  · intro i j a b ij
    linarith [J.low i j ij,highB i a,highB j b]
  · intro i j a b ij
    linarith [K.low i j ij,h.crossC i a,h.crossC j b]
#print axioms support
