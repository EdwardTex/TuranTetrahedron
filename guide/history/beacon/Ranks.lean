import Std
namespace Ranks
set_option maxHeartbeats 300000000
set_option maxRecDepth 20000
def b (h : Bool) : Nat := if h then 1 else 0

-- Six times the probability that k wins a tie-broken comparison.
def wins (k i : Nat) : Nat :=
  if k > i then 6 else if k == i then 3 else 0
def first (k i j : Nat) : Nat :=
  if k < max i j then 0 else 6 / (1+b (k==i)+b (k==j))
def last (k i j : Nat) : Nat :=
  if k > min i j then 0 else 6 / (1+b (k==i)+b (k==j))
def price (i j k : Nat) (ik jk h : Bool) : Nat :=
  if ik && jk then first k i j + b (!h)*(6-last k i j)
  else if ik || jk then 6*b (!h)+wins k (if ik then i else j)
  else 12*b (!h)
-- Tuple: 6 times price, and counts with 0,1,2 tied incident neighbours.
abbrev Row := Nat × Nat × Nat × Nat
def row (i j k : Nat) (ik jk h : Bool) : Row :=
  let p := price i j k ik jk h
  if h || k < max i j then (p,0,0,0) else
  match b (ik && i==k)+b (jk && j==k) with
  | 0 => (p,1,0,0)
  | 1 => (p,0,1,0)
  | _ => (p,0,0,1)
def plus (a b : Row) : Row :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)
def demand (n m l : Nat) : Nat :=
  max (max 12 (9+3*(n+m+l))) (max (6+6*(n+m)+3*l) (12*n+6*m+3*l))
def pair (i j k l : Nat) (ij kl ik il jk jl p q r s : Bool) : Nat × Nat :=
  if !(ij && kl) then (0,0) else
  let a := plus (row i j k ik jk p) (row i j l il jl q)
  let d := plus (row k l i ik il r) (row k l j jk jl s)
  let z := plus a d
  (z.1,demand z.2.1 z.2.2.1 z.2.2.2)

-- Six edges 01 02 03 12 13 23. Four faces 012 013 023 123.
def valid (i j k l : Nat) (a c d e f g p q r s : Bool) : Bool :=
  let x := pair i j k l a g c d e f p q r s
  let y := pair i k j l c f a d e g p r q s
  let z := pair i l j k d e a c f g q r p s
  decide (x.2+y.2+z.2 ≤ x.1+y.1+z.1)
def test (i j k l : Nat) : Prop :=
  ∀ a c d e f g p q r s : Bool,
    (p && q && r && s) = false → valid i j k l a c d e f g p q r s = true
theorem check0000 : test 0 0 0 0 := by unfold test; decide +kernel
#print axioms check0000
theorem check0001 : test 0 0 0 1 := by unfold test; decide +kernel
#print axioms check0001
theorem check0011 : test 0 0 1 1 := by unfold test; decide +kernel
#print axioms check0011
theorem check0111 : test 0 1 1 1 := by unfold test; decide +kernel
#print axioms check0111
theorem check0012 : test 0 0 1 2 := by unfold test; decide +kernel
#print axioms check0012
theorem check0112 : test 0 1 1 2 := by unfold test; decide +kernel
#print axioms check0112
theorem check0122 : test 0 1 2 2 := by unfold test; decide +kernel
#print axioms check0122
theorem check0123 : test 0 1 2 3 := by unfold test; decide +kernel
#print axioms check0123
end Ranks
