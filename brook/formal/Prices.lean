import RawPrice
import Transfer

namespace Tide
noncomputable section
open ExactPrice

def priceTable (i : Fin 1295600) : Row :=
  let l : ℕ := lane packedLow i.val + 1
  let d : ℕ := lane packedGap i.val + 1
  ⟨l, (l:ℤ) + d⟩

private theorem rowAccepted (l d : ℕ) (hl : 0 < l) (hd : 0 < d)
    (h : 48178861615546644403 * d ≤ 427033719741584087953355597 * l) :
    Accepted ⟨l, (l:ℤ) + d⟩ := by
  simp only [Accepted]
  omega

theorem tableAccepted (i : Fin 1295600) : Accepted (priceTable i) :=
  rowAccepted _ _ (Nat.succ_pos _) (Nat.succ_pos _) (packedAccepted i)

theorem pricedLookup (locate : Seven → Fin 1295600) : Priced (priceTable ∘ locate) :=
  fun G _ => tableAccepted (locate G)

def twicePriceTable (i : Fin 1295600) : Row :=
  ⟨2 * (priceTable i).lo, 2 * (priceTable i).hi⟩

private theorem twiceAccepted (r : Row) (h : Accepted r) :
    Accepted ⟨2*r.lo, 2*r.hi⟩ := by
  simp only [Accepted] at *
  omega

theorem twiceTableAccepted (i : Fin 1295600) : Accepted (twicePriceTable i) :=
  twiceAccepted _ (tableAccepted i)

theorem pricedTwice (locate : Seven → Fin 1295600) : Priced (twicePriceTable ∘ locate) :=
  fun G _ => twiceTableAccepted (locate G)

#print axioms pricedLookup
#print axioms pricedTwice
end
end Tide
