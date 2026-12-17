import Std

namespace ThreeLayers
-- The first nonidentical sign appears in the middle layer.
abbrev V := Fin 9
def col (x : V) := x.val % 3
def level (x : V) := x.val / 3
def arrow (x y : V) : Bool :=
  col y == (col x + if min (level x) (level y) == 1 then 2 else 1) % 3
def H (x y z : V) : Bool :=
  !(col x == col y && col y == col z) &&
  !(arrow x y && arrow x z || arrow y z && arrow y x || arrow z x && arrow z y)
def vs := List.finRange 9
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
theorem tails : ∀ x y, H x x y = arrow x y := by decide +kernel
theorem distinct : ∀ x y : V, x ≠ y → ¬ (∀ z, H x x z = H y y z) := by decide +kernel
theorem regular : ∀ x, (vs.map fun y => (H x x y).toNat).sum = 3 ∧
    (vs.map fun y => (vs.map fun z => (H x y z).toNat).sum).sum = 45 := by decide +kernel
theorem symm : ∀ x y z, H x y z = H y x z ∧ H x y z = H y z x := by decide +kernel
theorem tetra : ∀ x y z t, !(H x y z && H x y t && H x z t && H y z t) := by decide +kernel
#print axioms tails
#print axioms distinct
#print axioms regular
#print axioms symm
#print axioms tetra
end ThreeLayers
