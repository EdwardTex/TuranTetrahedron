import Std
namespace Ordered
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000
-- Integer price is twice the real charge. Vertices are ranked from low to high.
def b (a : Bool) : Nat := if a then 1 else 0
def c (i j k : Nat) (ij ik jk h : Bool) : Nat :=
  if !ij then 0
  else if !ik && !jk then 2*b (!h)
  else if ik && jk then b (k > max i j) + b (!h && k > min i j)
  else b (!h) + b (k > (if ik then i else j))

-- Four vertices are in increasing order. a b d e f g are 01 02 03 12 13 23.
-- p q r s are 012 013 023 123.
def blocks (a b' d e f g p q r s : Bool) : Nat :=
  b g * (c 0 1 2 a b' e p + c 0 1 3 a d f q)
  + b a * (c 2 3 0 g b' d r + c 2 3 1 g e f s)
  + b f * (c 0 2 1 b' a e p + c 0 2 3 b' d g r)
  + b b' * (c 1 3 0 f a d q + c 1 3 2 f e g s)
  + b e * (c 0 3 1 d a f q + c 0 3 2 d b' g r)
  + b d * (c 1 2 0 e a b' p + c 1 2 3 e f g s)
theorem four : ∀ a v d e f g p q r s : Bool,
    (p && q && r && s) = false →
    2 * (b a * b g + b v * b f + b d * b e) ≤ blocks a v d e f g p q r s := by
  decide +kernel

-- For i<j<k the larger endpoint of ij is j, of ik and jk is k.
-- Their three additional incidences are jk, jk, ik, respectively.
theorem three : ∀ a v e p : Bool, (p → (a || v || e)) →
    c 0 1 2 a v e p + c 0 2 1 v a e p + c 1 2 0 e a v p +
      b a * b e + 2 * b v * b e + 2*b p = 2*(b a+b v+b e) := by
  decide +kernel
#print axioms four
#print axioms three
end Ordered

namespace Ordered
-- Charge for a triple with at least one marked pair but no face.
theorem missing : ∀ a v e : Bool, (a || v || e) →
    2 ≤ c 0 1 2 a v e false + c 0 2 1 v a e false + c 1 2 0 e a v false := by
  decide +kernel
-- Two disjoint classes cannot both own a majority of the three positions.
theorem disjoint (a b c : Nat) (x y : Nat)
    (h : x ≠ y) (u : (a=x ∧ b=x) ∨ (a=x ∧ c=x) ∨ (b=x ∧ c=x))
    (v : (a=y ∧ b=y) ∨ (a=y ∧ c=y) ∨ (b=y ∧ c=y)) : False := by
  rcases u with h1|h1|h1 <;> rcases v with h2|h2|h2 <;> omega
#print axioms missing
#print axioms disjoint
end Ordered
