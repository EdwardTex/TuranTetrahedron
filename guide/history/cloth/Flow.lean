import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Shape
namespace Cloth
noncomputable section
open Finset
open scoped Classical
variable {V : Type} [Fintype V]
theorem escape {W : Type} [Fintype W] (w : W → ℝ) (pos : ∀ i, 0 < w i)
    (E : W → W → Prop) (U : W → Prop) (u : ∃ i, U i)
    (s r : W → ℝ) (src : ∀ i, s i = ∑ j, if E i j then w j else 0)
    (dst : ∀ j, r j = ∑ i, if E i j then w i else 0)
    (closed : ∀ i j, U i → E i j → U j) :
    ∃ i, U i ∧ (s i ≤ 0 ∨ ∃ j, E i j ∧ s i ≤ r j) := by
  by_contra! big
  let M := fun i j => if U i ∧ E i j then w j * w i / s i else 0
  have row : ∀ i, (∑ j, M i j) = if U i then w i else 0 := by
    intro i
    by_cases a : U i
    · have hs := (big i a).1
      calc
        _ = (∑ j, if E i j then w j else 0) * w i / s i := by
          simp [M,a,sum_mul,div_eq_mul_inv,ite_mul]
        _ = _ := by rw [←src i,if_pos a]; field_simp
    · simp [M,a]
  have col : ∀ j, U j → (∑ i, M i j) < w j := by
    intro j hj
    by_cases b : ∃ i, E i j
    · obtain ⟨k,hk⟩ := b
      have hr : 0 < r j := by
        rw [dst]
        exact sum_pos' (fun i _ => by split; exact (pos i).le; exact le_rfl)
          ⟨k,mem_univ _,by simpa [hk] using pos k⟩
      have elt : ∀ i, E i j → M i j < w j * w i / r j := by
        intro i a
        unfold M
        split
        · rename_i t
          exact div_lt_div_of_pos_left (mul_pos (pos j) (pos i)) hr ((big i t.1).2 j a)
        · exact div_pos (mul_pos (pos j) (pos i)) hr
      calc
        _ < ∑ i, if E i j then w j * w i / r j else 0 := by
          apply sum_lt_sum
          · intro i _
            by_cases h : E i j
            · rw [if_pos h]; exact (elt i h).le
            · simp [M,h]
          · exact ⟨k,mem_univ _,by simpa [hk] using elt k hk⟩
        _ = w j * (∑ i, if E i j then w i else 0) / r j := by
          simp [mul_sum,mul_ite,div_eq_mul_inv,sum_mul,ite_mul]
        _ = _ := by rw [←dst j]; field_simp
    · push_neg at b
      simpa [M,b] using pos j
  have weak : ∀ j, (∑ i, M i j) ≤ if U j then w j else 0 := by
    intro j
    split
    · rename_i a; exact (col j a).le
    · rename_i a
      have h : ∀ i, ¬(U i ∧ E i j) := fun i f => a (closed i j f.1 f.2)
      simp [M,h]
  obtain ⟨j,hj⟩ := u
  have abs : (∑ j, ∑ i, M i j) < ∑ j, if U j then w j else 0 :=
    sum_lt_sum (fun j _ => weak j) ⟨j,mem_univ _,by simpa [hj] using col j hj⟩
  rw [sum_comm] at abs
  simp only [row,lt_self_iff_false] at abs
variable {m : Mass V} {e : ℝ} {A B C : Row m e}
lemma join_none (P : Step A B) (Q : Step B C) (R : Step C A)
    (hd : 2-e ≤ A.G+B.G+C.G)
    (nP : ∀ x y z, P.E x y → Q.E y z → False)
    (nQ : ∀ x y z, Q.E x y → R.E y z → False)
    (nR : ∀ x y z, R.E x y → P.E y z → False)
    (x y : V) (xy : P.E x y) : 1-2*e ≤ C.G := by
  have a : A.r x = 0 := by
    rw [R.dst]
    have h : ∀ j, ¬R.E j x := fun j f => nR j x y f xy
    simp [inc,Mass.vol,h]
  have b : B.s y = 0 := by
    rw [Q.src]
    have h : ∀ j, ¬Q.E y j := fun j f => nP x y j xy f
    simp [out,Mass.vol,h]
  linarith [P.rep x y xy,A.deg x,B.deg y,A.su x,B.tl y]
lemma split_none (P : Step A B) (Q : Step B C) (R : Step C A)
    (hd : 2-e ≤ A.G+B.G+C.G) (hs : e ≤ 1/110)
    (nP : ∀ x y z, P.E x y → Q.E y z → False)
    (nQ : ∀ x y z, Q.E x y → R.E y z → False)
    (nR : ∀ x y z, R.E x y → P.E y z → False)
    (x y b c : V) (xy : P.E x y) (bc : Q.E b c) : False := by
  have ga := join_none Q R P (by linarith) nQ nR nP b c bc
  have gc := join_none P Q R hd nP nQ nR x y xy
  have a : A.r x = 0 := by
    rw [R.dst]
    have h : ∀ j, ¬R.E j x := fun j f => nR j x y f xy
    simp [inc,Mass.vol,h]
  have d : C.s c = 0 := by
    rw [R.src]
    have h : ∀ j, ¬R.E c j := fun j f => nQ b c j bc f
    simp [out,Mass.vol,h]
  have p : A.s x + C.r c ≤ 1 := by
    rw [P.src,Q.dst]
    exact m.disjoint _ _ (fun j => nP x j c)
  linarith [A.deg x,A.tl x,C.deg c,C.tl c]

theorem has_chain (P : Step A B) (Q : Step B C) (R : Step C A)
    (hd : 2-e ≤ A.G+B.G+C.G) (hs : e ≤ 1/110) :
    (∃ i j k, P.E i j ∧ Q.E j k) ∨ (∃ i j k, Q.E i j ∧ R.E j k) ∨
    (∃ i j k, R.E i j ∧ P.E j k) := by
  by_contra! n
  obtain ⟨np,nq,nr⟩ := n
  have hP : ∀ i j, ¬ P.E i j := by
    intro i j ij
    have gc := join_none P Q R hd np nq nr i j ij
    have hq : ∀ a b, ¬ Q.E a b := fun a b => split_none P Q R hd hs np nq nr i j a b ij
    have hr : ∀ a b, ¬ R.E a b := fun a b ab =>
      split_none R P Q (by linarith) hs nr np nq a b i j ab ij
    have u := C.deg i
    rw [Q.dst,R.src] at u
    simp [inc,out,Mass.vol,hq,hr] at u
    linarith [C.tl i]
  have hQ : ∀ i j, ¬ Q.E i j := by
    intro i j ij
    have ga := join_none Q R P (by linarith) nq nr np i j ij
    have hr : ∀ a b, ¬ R.E a b := fun a b =>
      split_none Q R P (by linarith) hs nq nr np i j a b ij
    have u := A.deg i
    rw [R.dst,P.src] at u
    simp [inc,out,Mass.vol,hP,hr] at u
    linarith [A.tl i]
  obtain ⟨i,_⟩ := m.one
  have v := B.deg i
  rw [P.dst,Q.src] at v
  simp [inc,out,Mass.vol,hP,hQ] at v
  have k : ∀ a b, ¬R.E a b := by
    intro a b ab
    have := join_none R P Q (by linarith) nr np nq a b ab
    linarith [B.tl i]
  have u := C.deg i
  rw [Q.dst,R.src] at u
  simp [inc,out,Mass.vol,hQ,k] at u
  linarith [A.hall,B.tl i,C.tl i]

theorem hall (E : V → V → Prop) (t : V → ℝ) (G : ℝ)
    (h : ∀ i j, E i j → inc m E j ≤ t i+e) (he : 0 ≤ e)
    (g : ∀ i, G ≤ 1+out m E i-t i) (ht : ∀ i, 0 ≤ t i) : G ≤ 1+e := by
  obtain ⟨i,_,p⟩ := escape m.w m.pos E (fun _ => True) m.one (out m E) (inc m E)
    (fun _ => rfl) (fun _ => rfl) (by tauto)
  rcases p with p|⟨j,ij,k⟩
  · linarith [ht i,g i]
  · linarith [g i,h i j ij]
