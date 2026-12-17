import Std
namespace Ten
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
-- In the order i,k,x,j,n,l,y,u,w,v from ten.py.
def face (i j k : Fin 10) : Bool :=
  let d := [i.val,j.val,k.val]
  let b := d.map (fun x => if x < 3 then 0 else if x < 7 then 1 else 2)
  let x := b.count 0
  let y := b.count 1
  let z := b.count 2
  let p := d.count 0 + d.count 1
  let q := d.count 3 + d.count 4
  let r := d.count 7
  (x == 1 && y == 1 && z == 1) ||
  (x == 2 && y == 1 && (p != 2 || (d.count 1 == 2 && d.count 5 == 1))) ||
  (y == 2 && z == 1 && q != 2) ||
  (z == 2 && x == 1 && r != 2) ||
  (x == 3 && p == 2 && d.count 1 < 2) || (y == 3 && q == 2) ||
  (r == 2 && d.count 8 == 1) ||
  (p == 1 && q == 2) || (d.count 3 == 1 && r == 2) ||
  (r == 1 && p == 2 && d.count 1 < 2)
theorem free : ∀ i j k l : Fin 10,
    (face i j k && face i j l && face i k l && face j k l) = false := by
  decide +kernel
theorem symm : ∀ i j k : Fin 10, face i j k = face j i k ∧ face i j k = face j k i := by
  decide +kernel
theorem ten : (face 0 0 2 && face 3 3 6 && face 7 7 8 &&
    face 0 2 3 && face 3 6 7 && face 7 9 0 &&
    face 0 3 3 && face 3 7 7 && face 7 0 0 && face 0 3 7) = true := by
  decide +kernel
#print axioms free
#print axioms symm
#print axioms ten
end Ten
