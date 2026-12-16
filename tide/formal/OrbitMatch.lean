import Orbit
import PriceCheck

namespace Tide
open OrbitFast ExactPrice Cover7

private theorem orbitHits {n : Nat} {f : Nat → Bool} (h : OrbitFast.sweep f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [OrbitFast.sweep, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 i (by omega)

private theorem digit_eq (x o k i : Nat) (hi : i < k) :
    digit ((x >>> (256*o)) &&& ((1 <<< (256*k)) - 1)) i = lane x (o+i) := by
  rw [digit,Nat.shiftLeft_eq, Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      ← Nat.mod_mul_right_div_self]
  have h : 2^(256*i) * 2^256 ∣ (2:Nat)^(256*k) := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, ← Nat.mul_add, lane,base, pow_mul]

theorem checkedCost (checks : ∀ b, b < 6478 → block b = true) (i : Fin 1295600) :
    costOK (evaluated i.val) (lane packedLow i.val) (lane packedGap i.val) = true := by
  have hb : i.val/200 < 6478 := by omega
  have h := checks _ hb
  unfold block batch check at h
  have hi := Nat.mod_lt i.val (by decide : 0 < 200)
  have eq := orbitHits h _ hi
  rw [digit_eq _ _ _ _ hi, digit_eq _ _ _ _ hi, Nat.mul_comm (i.val/200),Nat.div_add_mod] at eq
  exact eq

theorem matchedOfOrbit
    (piece_eq : ∀ m : Nat, m < 2^35 → piece m = baseScore (decodeMask m))
    (checks : ∀ b, b < 6478 → block b = true) :
    ∀ i : Fin 1295600, concreteRow (model i) = twicePriceTable i := by
  intro i
  have h := checkedCost checks i
  unfold evaluated at h
  rw [orbit_eq piece piece_eq] at h
  simp only [costOK, Bool.and_eq_true, beq_iff_eq] at h
  unfold concreteRow model Score.row twicePriceTable priceTable
  congr 1
  · simpa only [Nat.cast_add,Nat.cast_one] using h.1
  · simpa only [Nat.cast_add,Nat.cast_one] using h.2

theorem pricedOfOrbit
    (piece_eq : ∀ m : Nat, m < 2^35 → piece m = baseScore (decodeMask m))
    (checks : ∀ b, b < 6478 → block b = true) :
    Priced concreteRow := by
  intro G h
  obtain ⟨i,p,e⟩ := catalogueCoverage G h
  rw [← concreteInvariant G p,e,matchedOfOrbit piece_eq checks i]
  exact twiceTableAccepted i

#print axioms pricedOfOrbit
end Tide
