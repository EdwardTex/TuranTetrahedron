import Pair
namespace Cloth
open scoped Classical
variable {V : Type} [Fintype V] {m : Mass V} {e : ℝ} {A B C : Row m e}
def big (A : Row m e) (i : V) := 1-10*e ≤ A.s i
def active (R : Step C A) (i : V) := ∃ j, R.E i j ∧ big A j
def bad (Q : Step B C) (R : Step C A) (i : V) := ∃ j, Q.E i j ∧ active R j
structure Shape (P : Step A B) (Q : Step B C) (R : Step C A) (X : V → Prop) : Prop where
  smallA : 1-40*e ≤ m.vol (big A)
  smallB : m.vol (bad Q R) ≤ 100*e
  lo : 1-273*e ≤ m.vol X + m.vol (active R)
  hi : m.vol X + m.vol (active R) ≤ 1+492*e
  crossB : ∀ i, X i → (∀ j, Q.E i j → ¬ active R j) ∧
      1-m.vol (active R)-136*e ≤ B.s i
  crossC : ∀ i, active R i → 1-54*e ≤ C.s i
  sameB : ∀ i, ¬bad Q R i → ¬X i → B.t i ≤ 326*e
  sameC : ∀ i, ¬active R i → C.t i ≤ 192*e

  cleanA : ∀ i, A.r i + A.s i - A.t i ≤ m.vol (active R)+233*e
  cleanB : ∀ i, bad Q R i → B.r i ≤ 55*e
  capC : ∀ i, C.r i ≤ 1 - m.vol (active R) + 110*e
  selectB : ∀ i, X i ↔ ¬bad Q R i ∧ 0 < B.s i ∧ 273*e < 1-m.vol (active R)

theorem shape (P : Step A B) (Q : Step B C) (R : Step C A)
    (he : 0 ≤ e) (hs : e ≤ 1/110) (hd : 2-e ≤ A.G + B.G + C.G)
    (h : heavy A) : ∃ X, Shape P Q R X := by
  let Y := active R
  let d := 1-m.vol Y
  have ha : 1-40*e ≤ m.vol (big A) := h
  have bigT : ∀ i, big A i → 1-40*e ≤ A.t i := by
    intro i hi
    exact ha.trans ((m.inc _ _ (by
      intro j hj
      unfold big at hi hj
      linarith)).trans (A.miss i))
  have ga : A.G ≤ m.vol Y + 40*e := by
    obtain ⟨i,hi⟩ := m.any (big A) (by linarith)
    have hh : A.r i ≤ m.vol Y := by
      rw [R.dst]
      exact m.inc _ _ fun j hj => ⟨i,hj,hi⟩
    linarith [bigT i hi,A.deg i,A.su i]
  have gc : d-42*e ≤ C.G := by unfold d; linarith [B.hall]
  have yes : ∀ i, Y i → C.r i ≤ 11*e ∧ 1-54*e ≤ C.s i ∧ C.G ≤ 1+52*e-A.G := by
    rintro i ⟨j,ij,hj⟩
    have v := bigT j hj
    unfold big at hj
    have ri : C.r i ≤ 11*e := by linarith [R.rgb i j ij]
    refine ⟨ri,?_,?_⟩
    · linarith [A.deg j,A.su j,B.hall,C.deg i,R.rep i j ij]
    · linarith [A.deg j,A.su j,C.deg i,C.su i,R.rep i j ij]
  have gb : 1-53*e ≤ B.G := by
    by_cases u : 0 < m.vol Y
    · obtain ⟨i,hi⟩ := m.any Y u
      linarith [(yes i hi).2.2]
    · unfold d at gc
      linarith [C.hall]
  have ex : ∀ i, bad Q R i → B.r i ≤ 55*e := by
    rintro i ⟨j,ij,hj⟩
    linarith [(yes j hj).2.1,Q.rgb i j ij]
  have exc : m.vol (bad Q R) ≤ 100*e := by
    have bound : m.vol (bad Q R) * (1/2) ≤ 50*e := by
      let E := fun i j => ¬P.E j i ∧ big A j
      have H := cap m E (bad Q R) (big A)
        (a:=1/2-40*e) (b:=10*e) (by
          intro i hi
          have v := m.add (fun j => big A j ∧ P.E j i) (E i) (by
            intro j a b; exact b.1 a.2)
          have l := m.inc (big A) (q:=fun j => (big A j ∧ P.E j i) ∨ E i j)
            (by unfold E; tauto)
          have k : m.vol (fun j => big A j ∧ P.E j i) ≤ B.r i := by
            rw [P.dst]; exact m.inc _ _ fun j hj => hj.2
          unfold out
          linarith only [l,v,k,ex i hi,ha,hs]) (by
            intro j hj
            have w := m.inc (fun i => E i j) (fun i => ¬P.E j i) (fun i a => a.1)
            rw [m.comp, ←show A.s j = m.vol (P.E j) from P.src j] at w
            unfold big at hj
            unfold inc
            linarith) (fun _ _ _ a => a.2)
      nlinarith only [H,m.ub (big A),m.ub (bad Q R),he]
    linarith
  have normal : ∀ i, ¬bad Q R i → B.s i ≤ d := by
    intro i hi
    rw [Q.src]
    unfold d out
    linarith [m.disjoint (Q.E i) Y (fun j a b => hi ⟨j,a,b⟩)]
  have inC : ∀ j, C.r j ≤ d+110*e := by
    intro j
    by_cases a : 0 < C.r j
    · rw [Q.dst] at a
      obtain ⟨i,ij⟩ := m.any _ a
      have u := Q.rep i j ij
      have k := B.deg i
      by_cases b : bad Q R i
      · linarith [ex i b,B.su i,m.ub Y,show d = 1-m.vol Y from rfl]
      · have v : B.r i ≤ 1 := by rw [P.dst]; exact m.ub _
        linarith [normal i b]
    · unfold d; linarith [m.ub Y]
  have no : ∀ i, ¬Y i → d-82*e ≤ C.r i ∧ C.t i ≤ 192*e := by
    intro i hi
    have si : C.s i ≤ 40*e := by
      rw [R.src]
      unfold out
      linarith [m.disjoint (R.E i) (big A) (fun j a b => hi ⟨j,a,b⟩)]
    constructor <;> linarith [C.deg i,C.tl i,inC i]
  let X := fun i => ¬bad Q R i ∧ 0 < B.s i ∧ 273*e < d
  have covers : ∀ i j, X i → Q.E i j → ¬ Y j := fun i j a b c => a.1 ⟨j,b,c⟩
  have high : ∀ i, X i → d-136*e ≤ B.s i := by
    intro i hi
    have hpos := hi.2.1
    rw [Q.src] at hpos
    obtain ⟨j,ij⟩ := m.any _ hpos
    have v : B.r i ≤ 1 := by rw [P.dst]; exact m.ub _
    linarith [(no j (covers i j hi ij)).1,Q.rep i j ij,B.deg i]
  refine ⟨X,ha,exc,?_,?_,fun i hi => ⟨fun j => covers i j hi,high i hi⟩,
    fun i hi => (yes i hi).2.1,?_,fun i hi => (no i hi).2,?_,ex,inC, fun _ => Iff.rfl⟩
  · by_cases a : 273*e < d
    · obtain ⟨j,hj⟩ := m.any (fun j => ¬Y j) (by rw [m.comp]; unfold d at a; linarith)
      have v : C.r j ≤ m.vol X + m.vol (bad Q R) := by
        rw [Q.dst, ←m.add X (bad Q R) (fun i x b => x.1 b)]
        apply m.inc
        intro i h
        by_cases b : bad Q R i
        · exact Or.inr b
        left
        refine ⟨b,?_,a⟩
        rw [Q.src]
        unfold out Mass.vol
        exact Finset.sum_pos' (fun k _ => by split; exact (m.pos k).le; exact le_rfl)
          ⟨j,Finset.mem_univ _,by simpa [h] using m.pos j⟩
      have := (no j hj).1
      change 1-273*e ≤ m.vol X + m.vol Y
      unfold d at this
      linarith
    · unfold d at a
      change 1-273*e ≤ m.vol X + m.vol Y
      linarith [m.nn X]
  · change m.vol X + m.vol Y ≤ _
    by_cases a : 273*e < d
    · have k := cap m Q.E X (fun j => ¬Y j) (a:=d-136*e) (b:=d+110*e) (by intro i hi; rw [←Q.src]; exact high i hi) (by intro j _; rw [←Q.dst]; exact inC j) covers
      rw [m.comp] at k
      change m.vol X * (d-136*e) ≤ d * (d+110*e) at k
      have w : m.vol X ≤ d+492*e := by
        apply le_of_mul_le_mul_right _ (show 0 < d-136*e by linarith)
        nlinarith only [a,he,k]
      unfold d at w
      linarith
    · have v : m.vol X = 0 := by simp [Mass.vol,X,a]
      linarith [m.ub Y]
  · intro i hi xi
    have v : B.r i ≤ 1 := by rw [P.dst]; exact m.ub _
    by_cases a : 273*e < d
    · have p : ¬0 < B.s i := fun p => xi ⟨hi,p,a⟩
      linarith [B.deg i]
    · linarith [normal i hi,B.deg i]

  · intro i
    have v : A.r i ≤ m.vol Y+193*e := by
      by_cases l : A.r i ≤ 193*e
      · linarith [m.nn Y]
      have w : A.r i ≤ m.vol Y := by
        rw [R.dst]
        apply m.inc
        intro j ji
        by_contra k
        linarith [(no j k).2,R.rep j i ji]
      linarith
    change _ ≤ m.vol Y+233*e
    by_cases l : A.s i ≤ 11*e
    · linarith [A.tl i]
    have h' : 1-40*e ≤ A.t i := by
      exact ha.trans ((m.inc _ _ (by
        intro j hj
        unfold big at hj
        linarith)).trans (A.miss i))
    linarith [A.su i]
