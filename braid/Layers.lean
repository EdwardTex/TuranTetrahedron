import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
namespace Braid.Layers
def mate (n a b : ℕ) :=
  let i := min a b
  let j := max a b
  if i%2 = j%2 then
    if i+j+1-i%2 < n then i+j+1-i%2 else 2*n-2+i%2-i-j
  else j-i-1+i%2
def sign (a b : ℕ) := min a b % 2

lemma comm (n a b : ℕ) : mate n a b = mate n b a := by
  unfold mate
  rw [min_comm a b,max_comm a b]

lemma bounded (n a b : ℕ) (ha : a < n) (hb : b < n) : mate n a b < n := by
  unfold mate
  dsimp only
  split_ifs <;> omega

lemma colours (n a b : ℕ) (ha : a < n) (hb : b < n) :
    sign a b = sign a (mate n a b) ∧ sign a b = sign b (mate n a b) := by
  unfold sign mate
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 3200000
theorem involutive (n a b : ℕ) (ha : a < n) (hb : b < n) :
    mate n a (mate n a b) = b := by
  generalize hx : mate n a b = c
  have hc := bounded n a b ha hb
  rw [hx] at hc
  unfold mate at hx ⊢
  dsimp only at hx ⊢
  split_ifs at hx <;> split_ifs <;> omega

def complete {n : ℕ} (a b : Fin n) : Fin n := ⟨mate n a b,bounded n a b a.isLt b.isLt⟩
theorem swap {n : ℕ} (a b : Fin n) : complete a b = complete b a :=
  Fin.ext (comm n a b)
theorem undo {n : ℕ} (a b : Fin n) : complete a (complete a b) = b :=
  Fin.ext (involutive n a b a.isLt b.isLt)

def partner {n : ℕ} (a : Fin n) : Equiv.Perm (Fin n) :=
  ⟨complete a,complete a,undo a,undo a⟩
theorem uniform {n : ℕ} (a c : Fin n) :
    ∃! b : Fin n, complete a b = c := (partner a).bijective.existsUnique c

theorem monochromatic {n : ℕ} (a b : Fin n) :
    sign a b = sign a (complete a b) ∧ sign a b = sign b (complete a b) :=
  colours n a b a.isLt b.isLt
#print axioms bounded
#print axioms undo
#print axioms uniform
#print axioms monochromatic
end Braid.Layers
