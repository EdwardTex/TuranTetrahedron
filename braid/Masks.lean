import Rows
import Mathlib.Data.Fintype.Pi
namespace Braid
abbrev C := Fin 3
def one (b : Bool) : Nat := if b then 1 else 0
def core (a b c : C) : Bool :=
  (a == b && (a.val+1)%3 == c.val) ||
  (b == c && (b.val+1)%3 == a.val) ||
  (c == a && (c.val+1)%3 == b.val) ||
  (a != b && b != c && c != a)
def pack (A : C → C → Bool) : Nat :=
  one (A 0 0) + 2*one (A 0 1) + 4*one (A 0 2) +
    8*one (A 1 1) + 16*one (A 1 2) + 32*one (A 2 2)
def mask (B : C → Bool) : M :=
  ⟨(one (B 0) + 2*one (B 1) + 4*one (B 2))%8, Nat.mod_lt _ (by decide)⟩
def weight (A : C → C → Bool) : Nat :=
  one (A 0 0) + one (A 0 1) + one (A 0 2) +
  one (A 1 0) + one (A 1 1) + one (A 1 2) +
  one (A 2 0) + one (A 2 1) + one (A 2 2)

def sym (A : C → C → Bool) := ∀ a b, A a b = A b a
def freeOne (A : C → C → Bool) := ∀ a b c : C,
  core a b c = true → A a b = true → A a c = true → A b c = true → False
def freeTwo (A A' : C → C → Bool) (B : C → Bool) := ∀ a b : C,
  A a b = true → A' a b = true → B a = true → B b = true → False

def fromTag (m : Nat) (a b : C) : Bool :=
  let k := if a == 0 || b == 0 then max a.val b.val
    else if a == 1 && b == 1 then 3 else if a == 2 && b == 2 then 5 else 4
  (m >>> k) &&& 1 == 1

theorem legalPack (A : C → C → Bool) (hs : sym A) (hf : freeOne A) :
    pack A < 64 ∧ legal (pack A) = true ∧
    val (pack A) = (weight A : Int) ∧ ∀ a b, fromTag (pack A) a b = A a b := by
  revert A
  unfold sym freeOne
  native_decide

theorem compatible : ∀ (i j : J) (B : C → Bool),
    (∀ a b : C, fromTag (tag i) a b = true → fromTag (tag j) a b = true →
      B a = true → B b = true → False) → pairOK i j (mask B) := by native_decide

theorem tripleOK : ∀ (B B' B'' : C → Bool), (∀ a, B a = true →
    B' a = true → B'' a = true → False) → tri (mask B) (mask B') (mask B'') = 1 := by
  native_decide

theorem countMask : ∀ (B : C → Bool), size (mask B) =
    ((one (B 0) + one (B 1) + one (B 2) : Nat) : Int) := by native_decide

theorem coreCount :
    (((List.finRange 3).map fun a => ((List.finRange 3).map fun b =>
       ((List.finRange 3).map fun c => one (core a b c)).sum).sum).sum = 15) := by
  decide +kernel
#print axioms legalPack
#print axioms compatible
#print axioms tripleOK
#print axioms countMask
#print axioms coreCount
end Braid
