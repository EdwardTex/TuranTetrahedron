import Std
namespace Priority
-- Marked vertices may be removed only when all their neighbours
-- are marked and have a larger priority key.
variable {V : Type} (edge : V → V → Prop) (mark : V → Prop) (key : V → Nat)
def remove (i : V) := mark i ∧ ∀ j, edge i j → mark j ∧ key i < key j
def keep (i : V) := mark i ∧ ¬ remove edge mark key i
theorem cover (sym : ∀ i j, edge i j → edge j i)
    (orig : ∀ i j, edge i j → mark i ∨ mark j)
    (i j : V) (h : edge i j) :
    keep edge mark key i ∨ keep edge mark key j := by
  classical
  by_cases hi : remove edge mark key i
  · right
    have r := hi.2 j h
    exact ⟨r.1,fun hj => Nat.lt_asymm r.2 (hj.2 i (sym i j h)).2⟩
  by_cases hj : remove edge mark key j
  · exact Or.inl ⟨(hj.2 i (sym i j h)).1,hi⟩
  exact (orig i j h).elim (fun x => Or.inl ⟨x,hi⟩) (fun x => Or.inr ⟨x,hj⟩)
#print axioms cover
end Priority
