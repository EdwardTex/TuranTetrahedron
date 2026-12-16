import Std
namespace Seven
set_option maxHeartbeats 18000000
-- Vertex 0 is the root and the consecutive pairs are 12, 34, 56.
def group (i : Nat) := (i-1)/2
def direction (a b c i j : Nat) :=
  let t := if i + j == 1 then a else if i + j == 2 then b else c
  if i < j then t == 1 else t == 2
def H (a b c x y z : Nat) :=
  let i := group x
  let j := group y
  let k := group z
  if x == 0 then j != k else
  if i == j then direction a b c i k else
  if j == k then direction a b c j i else false
def all3 (P : Nat → Bool) := P 0 && P 1 && P 2
def four (P : Nat → Nat → Nat → Nat → Bool) :=
  (List.range 4).all fun i => (List.range 5).all fun j =>
    (List.range 6).all fun k => (List.range 7).all fun l =>
      !(decide (i < j ∧ j < k ∧ k < l)) || P i j k l
theorem legal : (all3 fun a => all3 fun b => all3 fun c =>
    four fun i j k l => !(H a b c i j k && H a b c i j l &&
      H a b c i k l && H a b c j k l)) = true := by decide +kernel
#print axioms legal
end Seven
