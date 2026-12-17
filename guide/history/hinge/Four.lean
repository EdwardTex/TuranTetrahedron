import Std
namespace Quad
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
abbrev Graph := Fin 64
abbrev Vertices := Fin 16
def b (x : Bool) : Nat := if x then 1 else 0
def size (s : Vertices) : Nat :=
  b (s.val.testBit 0)+b (s.val.testBit 1)+b (s.val.testBit 2)+b (s.val.testBit 3)
def covers (g : Graph) (s : Vertices) : Bool :=
  let f := fun i j k => !g.val.testBit k || s.val.testBit i || s.val.testBit j
  f 0 1 0 && f 0 2 1 && f 0 3 2 && f 1 2 3 && f 1 3 4 && f 2 3 5
def tau (g : Graph) : Nat :=
  if g.val == 0 then 0 else
  if covers g 1 || covers g 2 || covers g 4 || covers g 8 then 1
  else if g.val == 63 then 3 else 2
theorem lower : ∀ g : Graph, ∀ s : Vertices, covers g s → tau g ≤ size s := by
  decide +kernel
def witness (g : Graph) : Vertices :=
  ((List.finRange 16).find? fun s => covers g s && (tau g == size s)).getD 0
theorem attained : ∀ g : Graph, covers g (witness g) ∧ tau g = size (witness g) := by
  decide +kernel
#print axioms lower
#print axioms attained
end Quad
