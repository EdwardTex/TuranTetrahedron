import Checked

namespace Cover7
def extent (s : Bool) : Nat := if s then 20 else 35
def count (s : Bool) : Nat := if s then 964 else 1295600
def entry (s : Bool) (i : Nat) : Nat := if s then six i else seven i
def reaches (s : Bool) (m r : Nat) (p : Fin 5040) : Prop :=
  (s = true → vertex p 6 = 6) ∧
  ∀ i j k : V, i < j → j < k → (s = false ∨ k < 6) →
    m.testBit (pos i j k) =
      (entry s r).testBit (pos (vertex p i) (vertex p j) (vertex p k))

theorem resolve {s : Bool} {m code : Nat} (h : verify s m code = true)
    (free : ∀ q, goodQ s q = true → badAt m q ≠ true) :
    ∃ r : Fin (count s), ∃ p : Fin 5040, reaches s m r.val p := by
  unfold verify at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have q : code-1 < 64 := by omega
    have g := q_order s ⟨code-1, q⟩ h.1
    exfalso
    apply free _ g
    have h' := h.2
    cases s <;> simp only [q6, q7, quads, Vector.getElem_ofFn, Bool.false_eq_true,
      ite_false, ite_true] at h' <;> exact h'
  · let p : Fin 5040 := ⟨(code-64)%5040, Nat.mod_lt _ (by decide)⟩
    let r := (code-64)/5040
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨⟨r,h.1.1⟩,p,?_,?_⟩
    · intro hs
      have a := h.1.2
      simp only [hs, Bool.not_true, Bool.false_or, beq_iff_eq] at a
      exact a
    · intro i j k hij hjk hs
      obtain ⟨t,u,v⟩ := tri_pos i j k hij hjk
      have l : pos i j k < (if s then 20 else 35) := by
        cases s
        · exact u
        · exact v (hs.resolve_left (by decide))
      have b := hits h.2 _ l
      rw [dif_pos u, beq_iff_eq] at b
      have a : table[p.val][pos i j k] =
          pos (vertex p i) (vertex p j) (vertex p k) := by
        rw [pt p ⟨pos i j k, u⟩]
        simp only [pidx,t]
      rw [← a]
      exact b

theorem packBits (f : Nat → Bool) (n : Nat) :
    ∃ x : Nat, x < 2^n ∧ ∀ i, i < n → x.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    let v := if f n then 1 else 0
    refine ⟨2^n*v + x, ?_, ?_⟩
    · rw [Nat.pow_succ]
      unfold v
      split <;> simp <;> omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ hx]
      split
      · exact he _ (by omega)
      · have : i = n := by omega
        subst i
        simp only [Nat.sub_self]
        unfold v
        cases f n <;> decide
end Cover7
