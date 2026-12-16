import Coverage
import Packet
import CutCore
namespace Tide
namespace Slice
noncomputable section
private theorem ixBound : ∀ a b c : V, ¬(a = b ∨ b = c ∨ a = c) → index a b c < 35 := by decide +kernel
private theorem fragment (m q t : Nat) (hq : q = t / 7) :
    ((m >>> (7*q)) % 128).testBit (t%7) = m.testBit t := by
  rw [show 128 = 2^7 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have h : t%7 < 7 := by omega
  rw [decide_eq_true h, Bool.true_and, show 7*q+t%7 = t by omega]
private theorem reconstruct (m : Nat) (a b c : V) :
    part 0 (m%128) a b c + part 1 ((m >>> 7)%128) a b c +
    part 2 ((m >>> 14)%128) a b c + part 3 ((m >>> 21)%128) a b c +
    part 4 ((m >>> 28)%128) a b c = (bit (decodeMask m a b c)).toNat := by
  by_cases h : a = b ∨ b = c ∨ a = c
  · simp [part,decodeMask,h,bit]
  have bnd := ixBound a b c h
  have lt : index a b c / 7 < 5 := by omega
  have ht : Cover7.pos a b c = index a b c := rfl
  have right : (bit (decodeMask m a b c)).toNat = (m.testBit (index a b c)).toNat := by
    simp only [decodeMask, if_neg h, ht]
    cases m.testBit (index a b c) <;> simp [bit]
  rw [right]
  generalize eq : index a b c / 7 = j at lt
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  all_goals
    have hv := fragment m _ (index a b c) eq.symm
    norm_num at hv
    simp [part,h,eq,hv]
end
end Slice
open Slice
theorem cut_eq {n : Nat} (p : Fin n → Fin 7) (m : Nat) :
    cut p m = Packet.mask (sample (decodeMask m) p) := by
  unfold cut Slice.read prepare piece lut
  simp only [Vector.getElem_ofFn]
  unfold Packet.mask
  rw [show Packet.positions n = coords n by rfl]
  generalize coords n = l
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldr_cons,sample] at ih ⊢
    have h := Slice.reconstruct m (p t.1) (p t.2.1) (p t.2.2)
    omega
#print axioms cut_eq
end Tide
