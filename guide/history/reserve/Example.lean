import Std
namespace Six
set_option maxHeartbeats 40000000
set_option maxRecDepth 10000
-- 0,1 = K,X ; 2,3 = J,Y ; 4,5 = U,W.
def face (i j k : Fin 6) : Bool :=
  let a := [i.val,j.val,k.val]
  let b := a.map (· / 2)
  let x := b.count 0
  let y := b.count 1
  let z := b.count 2
  let p := a.count 0
  let q := a.count 2
  let r := a.count 4
  (x == 1 && y == 1 && z == 1) ||
  (x == 2 && y == 1 && p != 2) ||
  (y == 2 && z == 1 && q != 2) ||
  (z == 2 && x == 1 && r != 2) ||
  (x == 3 && p == 2) || (y == 3 && q == 2) || (z == 3 && r == 2) ||
  (p == 1 && q == 2) || (q == 1 && r == 2) || (r == 1 && p == 2)
theorem free : ∀ i j k l : Fin 6,
    (face i j k && face i j l && face i k l && face j k l) = false := by
  decide +kernel
theorem symm : ∀ i j k : Fin 6, face i j k = face j i k ∧ face i j k = face j k i := by
  decide +kernel
theorem ten : (face 0 0 1 && face 2 2 3 && face 4 4 5 &&
    face 0 1 2 && face 2 3 4 && face 4 5 0 &&
    face 0 2 2 && face 2 4 4 && face 4 0 0 && face 0 2 4) = true := by
  decide +kernel
#print axioms free
#print axioms symm
#print axioms ten
end Six
