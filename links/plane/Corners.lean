import Std
namespace Plane
set_option maxHeartbeats 5000000
def masks := [0,1,2,3]
def bits := [0,1]
def single (v : Nat) := v == 1 || v == 2
def delta (v : Nat) : Int := (v.testBit 1).toNat - (v.testBit 0).toNat
-- For an external point on one side of three i's, p,q,r are
-- the masks on 12,13,23. The forbidden triangle uses opposite
-- internal colors at slots 12 and 13.
def allowed (p q r : Nat) : Bool :=
  r == 0 || !(p.testBit 0 && q.testBit 1 || p.testBit 1 && q.testBit 0)
def corners (u a b v : Nat) : Bool :=
  delta u == delta a && delta b == delta v &&
  allowed u u u && allowed v v v &&
  allowed u a a && allowed a u b && allowed b b u &&
  allowed v b b && allowed b v a && allowed a a v

-- u is the diagonal of an active row. A neutral row indexed by v
-- cannot accept either state in the column indexed by u.
theorem row : (masks.all fun u => masks.all fun a => masks.all fun b =>
    masks.all fun v => !(corners u a b v) ||
    (u != 3 && v != 3 && (!single u || (a == u && b == v)))) = true := by
  decide +kernel

-- Once an active and a neutral row have zero mixed difference,
-- the neutral row is constant across columns.
theorem flat : (masks.all fun u => masks.all fun a => masks.all fun b =>
    (u != a || (bits.all fun r =>
      (u.testBit r).toNat+(b.testBit r).toNat ==
      (a.testBit r).toNat+(0 : Nat)) == false || b == 0)) = true := by decide +kernel

-- With two different row signs, a distance at least 2 on the opposite
-- end forces both off-diagonal entries and excludes both loops.
theorem large : (bits.all fun u => bits.all fun a => bits.all fun b => bits.all fun v =>
    (a+b < u+v+2 || (u == 0 && v == 0 && a == 1 && b == 1))) = true := by
  decide +kernel

-- Same-sign rows forbid the opposite face upon copying its cross states.
theorem copy : (bits.all fun r => bits.all fun s => bits.all fun x =>
    (r != s || x == 0 || bits.any fun t => r == t && s == t && x == 1)) = true := by
  decide +kernel

-- For a directed path k -> i -> j, fix the jk state. Allowed pairs
-- (a,b) use a sign on j and a binary class on k. No two accepted
-- pairs may have different k classes, regardless of the two j signs.
def hits (m a b : Nat) := m.testBit (2*a+b)
def pathOK (m : Nat) : Bool :=
  bits.all fun a => bits.all fun b => bits.all fun c => bits.all fun d =>
  bits.all fun r => !(hits m a b && hits m c d && a == r && b != d)
theorem path : ((List.range 16).all fun m => !pathOK m ||
    bits.any fun b => bits.all fun a => !hits m a b) = true := by decide +kernel

-- Two opposite directions available on the same ordered letter pair.
-- The checkerboard gives four nonmonochromatic column and row tests.
def square (x y z t : Bool) :=
  (x || z) && (y || t) && (!x || !y) && (!z || !t)
theorem checkers : square true false false true = true := by decide
#print axioms row
#print axioms flat
#print axioms large
#print axioms copy
#print axioms path
#print axioms checkers
end Plane

namespace Plane
-- Three letters with a binary relation represented by the 6 nonloop bits.
def letters := [0,1,2]
def link (m i j : Nat) :=
  i != j && m.testBit (2*i + if j < i then j else j-1)
def occupied (m j : Nat) := letters.any fun i => link m j i
def restrictions (m : Nat) :=
  letters.all fun i => letters.all fun j =>
    !(link m i j) ||
    (!occupied m j && letters.all fun k => k == i || k == j ||
      (!link m i k && !link m k j))
theorem graphs : (List.range 64).filter restrictions =
    [0,1,2,4,8,16,32] := by decide +kernel

def permutation (m : Nat) :=
  (letters.all fun i =>
    (letters.filter (fun j => link m i j)).length == 1 &&
    (letters.filter (fun j => link m j i)).length == 1)
theorem cycles : (List.range 64).filter permutation = [25,38] := by decide +kernel
#print axioms graphs
#print axioms cycles
end Plane
