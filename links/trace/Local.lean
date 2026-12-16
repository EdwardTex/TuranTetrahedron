import Std
namespace TraceRule

def delta (a b c d : Bool) : Int :=
  (b.toNat : Int) + c.toNat - a.toNat - d.toNat

-- The parts of the difference that depend on the opposite pair cancel.
theorem opposite (a b c d a' b' c' d' : Bool)
    (h : delta a b c d = delta a' b' c' d') :
    (b.toNat : Int) - a.toNat - (d.toNat - (c.toNat : Int)) =
    (b'.toNat : Int) - a'.toNat - (d'.toNat - (c'.toNat : Int)) := by
  unfold delta at h
  omega

theorem corners (a b c d : Bool) :
    -2 ≤ delta a b c d ∧ delta a b c d ≤ 2 ∧
    (delta a b c d = 2 → a = false ∧ b = true ∧ c = true ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def full (f : Bool → Bool → Bool) : Prop :=
  delta (f false false) (f false true) (f true false) (f true true) = 2

-- Four cross-pair choices are 0 1 / 1 0.
theorem rectangle (r s t u : Bool → Bool → Bool)
    (a : full r) (b : full s) (c : full t) (d : full u) :
    r false true = true ∧ s true false = true ∧
    t false true = true ∧ u true false = true := by
  have key (f : Bool → Bool → Bool) (e : full f) :=
    (corners (f false false) (f false true) (f true false) (f true true)).2.2 e
  exact ⟨(key r a).2.1,(key s b).2.2.1,(key t c).2.1,(key u d).2.2.1⟩

theorem charge (k l : Nat) (a : k ≤ 2) (b : l ≤ 2)
    (avoid : ¬(k = 2 ∧ l = 2)) :
    (if k + l = 0 then 0 else 1) ≤ k + l ∧
    k + l ≤ 3 * (if k + l = 0 then 0 else 1) := by
  split <;> omega

def face (a b : Bool) := a != b
theorem rodl (a b c : Bool) : !(face a b && face a c && face b c) = true := by
  cases a <;> cases b <;> cases c <;> decide
#print axioms opposite
#print axioms corners
#print axioms rectangle
#print axioms charge
#print axioms rodl
end TraceRule
