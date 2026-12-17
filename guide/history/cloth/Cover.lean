import Base
import Mathlib.Data.Fintype.Basic
set_option synthInstance.maxSize 2048
namespace Cloth.Cover
abbrev Cell := Fin 12
def col (i : Cell) := i.val / 4
def bit (i : Cell) (j : Bool) := i.val.testBit (if j then 0 else 1)
def permit (k : Nat) (i : Cell) :=
  (col i != 0 || bit i false) && (col i != k || bit i true)
def arc (k : Nat) (i j : Cell) (b : Bool) : Bool :=
  if col i == k then true
  else if col i == (k+1)%3 then bit i b && !(bit j b)
  else bit i b
def link (k : Nat) (i j : Cell) (b : Bool) : Bool :=
  if col i == col j then !(bit i b && bit j b)
  else if col j == (col i+1)%3 then arc k i j b else arc k j i b
def pick (m : Fin 4096) (i : Cell) := m.val.testBit i.val
def indep (k : Nat) (m : Fin 4096) : Bool :=
  decide (∀ i : Cell, pick m i = true → permit k i = true) &&
  decide (∀ i j : Cell, pick m i = true → pick m j = true →
    (link 0 i j false && link k i j true) = false)
def both (i : Cell) := !(bit i false || bit i true)
def cover (k : Nat) (m : Fin 4096) : Prop :=
  (∀ i : Cell, pick m i = true → both i = false) ∧
  ((∃ c : Fin 3, ∀ i : Cell, permit k i = true →
    (pick m i || both i) = true → col i ≠ c.val) ∨
  (∃ c : Fin 3, ∃ b : Fin 2, ∀ i : Cell, permit k i = true →
    (pick m i || both i) = true → col i = c.val ∨ bit i (b.val == 1) = false))
instance (k : Nat) (m : Fin 4096) : Decidable (cover k m) := by unfold cover; infer_instance
theorem finite_cover : ∀ k : Fin 3, ∀ m : Fin 4096, indep k m = true → cover k m := by
  native_decide
#print axioms finite_cover
