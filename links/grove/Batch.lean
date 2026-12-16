import Std
namespace Grove
-- Marks encode membership in the pivot set and in a proposed independent set.
structure Mark where
  pivot : Bool
  chosen : Bool
deriving DecidableEq

def change (u v : Mark) (old : Bool) : Bool :=
  if u.pivot then !v.pivot && v.chosen
  else if v.pivot then u.chosen
  else old && !(u.chosen && v.chosen)

def marks : List Mark :=
  [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]

theorem noNewTriangle (x y z : Mark) (a b c : Bool) :
    (change x y a && change y z b && change z x c) = true →
    (a && b && c) = true := by
  revert x y z a b c
  have h : (marks.all fun i => marks.all fun j => marks.all fun k =>
      [false,true].all fun a => [false,true].all fun b => [false,true].all fun c =>
        !(change i j a && change j k b && change k i c) || (a && b && c)) = true := by
    decide +kernel
  have mem (u : Mark) : u ∈ marks := by
    rcases u with ⟨_|_, _|_⟩ <;> decide
  intro i j k a b c
  simp only [List.all_eq_true] at h
  have ok := h i (mem i) j (mem j) k (mem k) a (by cases a <;> decide)
    b (by cases b <;> decide) c (by cases c <;> decide)
  intro ht
  rw [ht] at ok
  exact ok

#print axioms noNewTriangle
end Grove
