import Coverage
import Prices
import Concrete
import OrbitFast
import FintypePerm

open Cover7 OrbitFast
namespace Tide
noncomputable section

private def enumPerm (p : Fin 5040) : Equiv.Perm V :=
  Equiv.ofBijective (vertex p) (Finite.injective_iff_bijective.mp (perm_inj p))

private def key (f : V → V) : Nat :=
  (((((f 0).val*7+(f 1).val)*7+(f 2).val)*7+(f 3).val)*7+(f 4).val)*49 +
    (f 5).val*7 + (f 6).val

private theorem orderedKeys : StrictMono (fun p => key (vertex p)) :=
  Fin.strictMono_iff_lt_succ.mpr (by native_decide)

private theorem enumBij : Function.Bijective enumPerm := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  case refine_2 =>
    have eph := Fintype.card_perm (α := Fin 7)
    rw [Fintype.card_fin] at eph
    rw [Fintype.card_fin]
    have unique (a b : Fintype (Equiv.Perm (Fin 7))) :
        @Fintype.card _ a = @Fintype.card _ b :=
      congrArg (fun t => @Fintype.card _ t) (Subsingleton.elim a b)
    exact (show 5040 = Nat.factorial 7 by decide).trans (eph.symm.trans (unique _ _))
  intro p q h
  apply orderedKeys.injective
  exact congrArg key (congrArg (fun e : Equiv.Perm V => (e : V → V)) h)

private theorem bit_step (x : Nat) (b : Bool) (i : Nat) :
    (2*x + b.toNat).testBit i = if i < 1 then b else x.testBit (i-1) := by
  have hb : b.toNat < 2^1 := by cases b <;> decide
  rw [show 2*x = 2^1*x by rfl, Nat.testBit_two_pow_mul_add _ hb]
  split
  · have : i = 0 := by omega
    subst i
    cases b <;> decide
  · rfl

private theorem aux_bits (row : Vector Nat 35) (m : Nat)
    (k v : Nat) (hk : k ≤ 35) (i : Nat) (hi : i < 35) :
    (relabelAux row m k v).testBit i =
      if i < k then m.testBit row[i] else v.testBit (i-k) := by
  induction k generalizing v with
  | zero => simp [relabelAux]
  | succ k ih =>
    have kl : k < 35 := by omega
    rw [relabelAux, dif_pos kl, ih _ (by omega)]
    by_cases lt : i < k
    · rw [if_pos lt, if_pos (show i < k+1 by omega)]
    rw [if_neg lt,bit_step]
    by_cases eq : i = k
    · subst i
      simp
    rw [if_neg (show ¬i-k < 1 by omega), if_neg (show ¬i < k+1 by omega)]
    rw [Nat.sub_sub]

theorem relabel_lt (row : Vector Nat 35) (m : Nat) : relabel row m < 2^35 := by
  have b : ∀ k v, relabelAux row m k v < 2^k*(v+1) := by
    intro k
    induction k with
    | zero => intro v; simp [relabelAux]
    | succ k ih =>
      intro v
      rw [relabelAux, Nat.pow_succ, Nat.mul_assoc]
      refine Nat.lt_of_lt_of_le (ih _) (Nat.mul_le_mul_left _ ?_)
      generalize Nat.testBit m _ = d
      cases d <;> simp <;> omega
  simpa [relabel] using b 35 0

theorem relabel_match (m : Nat) (p : Fin 5040) :
    decodeMask (relabel table[p.val] m) = sample (decodeMask m) (enumPerm p) := by
  funext i j k
  apply sortedEq' (m := relabel table[p.val] m) (n := m) (e := enumPerm p)
  intro a b c ab bc
  obtain ⟨t,u,_⟩ := tri_pos a b c ab bc
  have spec := aux_bits table[p.val] m 35 0 (by decide) _ u
  rw [if_pos u, pt p ⟨pos a b c,u⟩] at spec
  simp only [pidx,t] at spec
  change (relabel table[p.val] m).testBit (pos a b c) =
    m.testBit (pos (enumPerm p a) (enumPerm p b) (enumPerm p c)) at spec
  exact spec

theorem sumTerms (f : Nat → Coeff) (n : Nat) (v : Coeff) :
    addTerms f n v = (∑ i ∈ Finset.range n, f i) + v := by
  induction n generalizing v with
  | zero => simp [addTerms]
  | succ n ih =>
    rw [addTerms, ih, Finset.sum_range_succ, add_assoc]
    rfl

theorem orbit_eq (piece : Nat → Coeff)
    (piece_eq : ∀ m : Nat, m < 2^35 → piece m = baseScore (decodeMask m)) (m : Nat) :
    orbit table piece m = symScore baseScore (decodeMask m) := by
  rw [orbit, sumTerms, ← Fin.sum_univ_eq_sum_range]
  change _ + (0 : Coeff) = _
  rw [add_zero, symScore]
  refine Fintype.sum_equiv (Equiv.ofBijective enumPerm enumBij) _ _ ?_
  intro p
  rw [dif_pos p.isLt, piece_eq _ (relabel_lt _ _), relabel_match m p]
  rfl

end
end Tide
