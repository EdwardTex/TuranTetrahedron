import Std
namespace PairCover
/- hit x y means that the pair in block x makes a face
with at least one vertex of block y. Both is the universal version. -/
variable {V : Type} (hit both : V → V → Prop)
def linked (x y : V) := hit x y ∨ hit y x
def noRoot (x y z : V) := ¬linked hit x y → ¬hit x z → both y z
-- If the i,j pair blocks have no mutual hits, every point of k must
-- be hit by one of the two pairs, or that point is an induced cone center.
theorem guard (a b c : V)
    (first : noRoot hit both a b c) (second : noRoot hit both a c b)
    (tetra : ¬(both b c ∧ both c b)) :
    linked hit a b ∨ linked hit a c := by
  by_cases p : linked hit a b
  · exact .inl p
  by_cases q : linked hit a c
  · exact .inr q
  exact False.elim (tetra ⟨first p (fun h => q (.inl h)),second q (fun h => p (.inl h))⟩)

-- The four conditions survive deleting either arc from each tied pair.
def keep (rank : V → Nat) (a b : V) :=
  hit a b ∧ (¬hit b a ∨ rank a < rank b)
theorem support (rank : V → Nat) (a b : V) (r : rank a ≠ rank b)
    (l : linked hit a b) : keep hit rank a b ∨ keep hit rank b a := by
  by_cases e : hit a b
  · by_cases f : hit b a
    · rcases Nat.lt_or_gt_of_ne r with h|h
      · exact .inl ⟨e,.inr h⟩
      · exact .inr ⟨f,.inr h⟩
    · exact .inl ⟨e,.inl f⟩
  · exact .inr ⟨Or.resolve_left l e, .inl e⟩
theorem noTwo (rank : V → Nat) (a b : V)
    (x : keep hit rank a b) (y : keep hit rank b a) : False := by
  exact Nat.lt_asymm (x.2.resolve_left (fun h => h y.1)) (y.2.resolve_left (fun h => h x.1))
theorem noSource (rank : V → Nat) (a b c : V)
    (forbidden : hit a b → hit a c → False) :
    keep hit rank a b → keep hit rank a c → False := fun x y => forbidden x.1 y.1
#print axioms guard
#print axioms support
#print axioms noTwo
#print axioms noSource
end PairCover
