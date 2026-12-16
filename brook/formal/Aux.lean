import Masks
namespace Cover7
theorem hits {n : Nat} {f : Nat → Bool} (h : sweep f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 i (by omega)

theorem six_lt : ∀ i : Fin 964, six i.val < 2^20 := by native_decide

theorem perm_inj : ∀ (p : Fin 5040) (i j : V),
    vertex p i = vertex p j → i = j := by native_decide

theorem pt (p : Fin 5040) (t : Fin 35) : table[p.val][t.val] = pidx p t.val := by
  have ht : (Vector.ofFn (n:=35) fun t => tri t.val).get t = tri t.val :=
    Vector.getElem_ofFn (f:= fun t => tri t.val) t.isLt
  simp only [table, triples, pidx, Vector.getElem_ofFn, ht]

def goodQ (s : Bool) (v : Q) : Bool :=
  let (a,b,c,d) := v
  decide (a < b ∧ b < c ∧ c < d ∧ (s = false ∨ d < 6))
theorem q_order : ∀ (s : Bool) (q : Fin 64), q.val < (if s then 15 else 35) →
  goodQ s (quad s q.val) = true := by native_decide

theorem tri_pos : ∀ i j k : V, i < j → j < k →
    tri (pos i j k) = (i,j,k) ∧ pos i j k < 35 ∧ (k < 6 → pos i j k < 20) := by
  native_decide
theorem pos_sw : ∀ i j k : V, pos i j k = pos j i k := by native_decide
theorem pos_ro : ∀ i j k : V, pos i j k = pos j k i := by native_decide
theorem t_dist : ∀ t : Fin 35, let (i,j,k) := tri t.val
    i < j ∧ j < k ∧ pos i j k = t.val ∧ (t.val < 20 → k < 6) := by native_decide

end Cover7
