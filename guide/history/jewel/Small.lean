import Std
namespace JewelTable
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
def bit (z i : Nat) : Int := if z.testBit i then 1 else 0
def w (z a b c : Nat) : Int := bit z (a+2*b+4*c)
def m (z a b c : Nat) : Int := bit z (4*a+2*b+c)
def t (i j : Nat) := (i >>> j) &&& 1
def A (z : Nat) := bit z 1 + bit z 2 - bit z 3
def B (z : Nat) := bit z 1 + bit z 4 - bit z 5
def C (z : Nat) := bit z 2 + bit z 4 - bit z 6
def free (f : Nat → Nat → Nat → Int) (g : Nat → Nat → Nat → Int) :=
  (List.range 64).all fun i =>
    let r := t i 0
    let s := t i 1
    let u := t i 2
    let a := t i 3
    let b := t i 4
    let c := t i 5
    (f r s u == 0) || (g r a b == 0) || (g s a c == 0) || (g u b c == 0)
def mono (z : Nat) : Bool :=
  bit z 0 == 0 && bit z 7 == 0 &&
  bit z 1 + bit z 2 + bit z 4 == bit z 3 + bit z 5 + bit z 6 &&
  decide (0 ≤ A z) && decide (0 ≤ C z) &&
  decide (B z * B z ≤ A z * C z) && free (w z) (w z)
theorem monoList : ((List.range 256).filter mono) = [0,12,34,36,48,60,68,102] := by
  decide +kernel
def G (z i : Nat) := m z i 0 1 + m z i 1 0 - m z i 0 0 - m z i 1 1
def mixed (k z : Nat) : Bool :=
  let x := bit z 4 + bit z 2 - bit z 0 - bit z 6
  let y := bit z 4 + bit z 1 - bit z 0 - bit z 5
  bit z 1 + bit z 5 == bit z 2 + bit z 6 &&
  G z 0 == G z 1 && decide (0 ≤ G z 0) &&
  decide (x*x ≤ 2*A k) && decide (y*y ≤ 2*C k) &&
  decide (A k*y*y+C k*x*x ≤ 2*(A k*C k - B k*B k)+2*x*y*B k) && free (w k) (m z)
theorem mixA : ((List.range 256).filter (mixed 102)) = [0,15,60,102,195,240] := by
  decide +kernel
theorem mixC : ((List.range 256).filter (mixed 36)) = [0,15,36,66,102,240] := by
  decide +kernel
#print axioms monoList
#print axioms mixA
#print axioms mixC
end JewelTable
