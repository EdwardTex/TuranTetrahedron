import Data
import Mathlib.Data.Fintype.Basic
namespace Braid

def legal (m : Nat) : Bool :=
  m &&& 3 != 3 && m &&& 24 != 24 && m &&& 36 != 36 && m &&& 22 != 22
def size (m : M) : Int :=
  ↑((m.val &&& 1) + (m.val >>> 1 &&& 1) + (m.val >>> 2 &&& 1))
def val (m : Nat) : Int :=
  ↑((m &&& 1) + (m >>> 3 &&& 1) + (m >>> 5 &&& 1) +
    2*((m >>> 1 &&& 1) + (m >>> 2 &&& 1) + (m >>> 4 &&& 1)))
def loss (i : J) := 5 - val (tag i)
def bad (i : J) : Int := if loss i = 0 then 0 else 1
def inside (v : M) : Nat :=
  match v.val with
  | 0 => 0 | 1 => 1 | 2 => 8 | 4 => 32
  | 3 => 11 | 5 => 37 | 6 => 56 | _ => 63
def pairOK (i j : J) (s : M) := tag i &&& tag j &&& inside s = 0
instance (i j : J) (s : M) : Decidable (pairOK i j s) := by unfold pairOK; infer_instance
def tri (a b c : M) : Int := if a.val &&& b.val &&& c.val = 0 then 1 else 0

theorem coverage : ∀ m : Fin 64, legal m.val = true ↔ ∃ i : J, tag i = m.val := by native_decide
theorem pricesOK : ∀ i : J, 0 ≤ price i ∧ price i ≤ 650000000000 ∧
    (bad i = 0 → price i = 0) ∧ 0 ≤ bad i ∧ 0 ≤ loss i := by native_decide

def score (i j k : J) (a b : M) (y : Int) : Int :=
  1000000000000*(243*size a-405-198*loss i)
  +price i*(297*(size a+size b)-1395-121*loss i+729*y)
  +81*dot i j k+30000000000*bad i

set_option maxHeartbeats 4000000
theorem rows : ∀ (i j k : J) (a : M), pairOK i j a →
    ∀ b : M, pairOK j k b → ∀ c : M, pairOK k i c →
    score i j k a c (tri a b c) + score j k i b a (tri a b c) +
      score k i j c b (tri a b c) ≤ 0 := by native_decide

#print axioms coverage
#print axioms pricesOK
#print axioms rows
end Braid
