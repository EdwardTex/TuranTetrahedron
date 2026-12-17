import Base
namespace Lace
open Cloth Finset
open scoped Classical
variable {V : Type} [Fintype V] {m : Mass V} {t h : ℝ}
structure Link (V : Type) where
  ab : V → V → Prop
  ac : V → V → Prop
  bb : V → V → Prop
  bc : V → V → Prop
  cc : V → V → Prop

structure Ready (J : Link V) (m : Mass V) (t h : ℝ) (A B C D : V → Prop) : Prop where
  lo : t-h ≤ m.vol D
  hi : m.vol D ≤ t+h
  ab : ∀ i, A i → m.vol (fun j => ¬J.ab i j) ≤ h
  ac : ∀ i, A i → m.vol (fun j => ¬D j ∧ ¬J.ac i j) ≤ h
  ca : ∀ j, C j → ¬D j → m.vol (fun i => ¬J.ac i j) ≤ h
  bb : ∀ i, B i → m.vol (fun j => ¬J.bb i j) ≤ h
  cc : ∀ i, C i → D i → m.vol (fun j => ¬J.cc i j) ≤ h
  bc : ∀ i, C i → D i → 2*t-h ≤ m.vol (fun j => J.bc j i)

lemma unionBound (m : Mass V) (S P Q : V → Prop)
    (cov : ∀ i, S i → P i ∨ Q i) : m.vol S ≤ m.vol P + m.vol Q := by
  unfold Mass.vol
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := cov i
  have := m.pos i
  split_ifs <;> first | tauto | linarith

lemma two (m : Mass V) (S P Q : V → Prop) (p : m.vol (fun i => ¬P i) ≤ h)
    (q : m.vol (fun i => ¬Q i) ≤ h) (edge : ∀ i, S i → P i → Q i → False) :
    m.vol S ≤ 2*h := by
  have z := unionBound m S (fun i => ¬P i) (fun i => ¬Q i) (by
    intro i hi
    have := edge i hi
    tauto)
  linarith

variable {J K : Link V} {A B C D U : V → Prop}
theorem parallel (j : Ready J m t h A B C D) (k : Ready K m t h A B C D)
    (h0 : 0 ≤ h)
    (bb : ∀ i l, B i → B l → J.bb i l → K.bb i l → False)
    (cc : ∀ i l, C i → C l → J.cc i l → K.cc i l → False)
    (ac : ∀ i l, A i → C l → J.ac i l → K.ac i l → False) :
    m.vol A + m.vol B + m.vol C ≤ 1+4*h := by
  have b : m.vol B ≤ 2*h := by
    by_cases p : 0 < m.vol B
    · obtain ⟨i,bi⟩ := m.any _ p
      exact two m B _ _ (j.bb i bi) (k.bb i bi) (fun l => bb i l bi)
    · linarith
  by_cases p : 0 < m.vol C
  · obtain ⟨i,ci⟩ := m.any _ p
    by_cases d : D i
    · have x := two m C _ _ (j.cc i ci d) (k.cc i ci d) (fun l => cc i l ci)
      linarith [m.ub A]
    · have x := two m A _ _ (j.ca i ci d) (k.ca i ci d)
        (fun l a => ac l i a ci)
      linarith [m.ub C]
  · linarith [m.ub A]

theorem offset (j : Ready J m t h A B C D) (k : Ready K m t h B C A U)
    (_t0 : 0 ≤ t) (ts : t ≤ 1/2) (h0 : 0 ≤ h)
    (ab : ∀ i l, A i → B l → J.ab i l → K.ac l i → False)
    (cc : ∀ i l, C i → C l → J.cc i l → K.bb i l → False)
    (ac : ∀ i l, A i → C l → J.ac i l → K.bc l i → False) :
    m.vol A + m.vol B + m.vol C ≤ 2-t+4*h := by
  have dich : m.vol B ≤ 2*h ∨ ∀ i, A i → U i := by
    by_cases p : ∃ i, A i ∧ ¬U i
    · obtain ⟨i,ai,ui⟩ := p
      exact Or.inl (two m B _ _ (j.ab i ai) (k.ca i ai ui) (fun l => ab i l ai))
    · right
      push_neg at p
      exact p
  by_cases p : ∃ i, C i ∧ D i
  · obtain ⟨i,ci,di⟩ := p
    have c := two m C _ _ (j.cc i ci di) (k.bb i ci) (fun l => cc i l ci)
    rcases dich with v|v
    · linarith [m.ub A]
    · linarith [m.ub B,m.inc A U v,k.hi]
  · push_neg at p
    have c := m.disjoint C D (fun i => p i)
    have d := j.lo
    rcases dich with v|v
    · linarith [m.ub A]
    · by_cases w : 0 < m.vol A
      · obtain ⟨i,ai⟩ := m.any _ w
        have u := k.bc i ai (v i ai)
        have x := unionBound m C (fun l => ¬D l ∧ ¬J.ac i l) (fun l => ¬K.bc l i)
          (by
            intro l cl
            have := ac i l ai cl
            have := p l cl
            tauto)
        rw [m.comp] at x
        linarith [m.ub B,m.inc A U v,k.hi,j.ac i ai]
      · linarith [m.ub B]
#print axioms parallel
#print axioms offset
