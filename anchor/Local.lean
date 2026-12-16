import Std
namespace DualExample
set_option maxHeartbeats 30000000
def C := [0,1,2]
def bits := [0,1]
def cyc (x y z : Nat) :=
  (x != y && y != z && x != z) ||
  (x == y && z == (x+1)%3) ||
  (x == z && y == (x+1)%3) ||
  (y == z && x == (y+1)%3)

/-- The cyclic template includes repeated labels. -/
theorem free : (C.all fun x => C.all fun y => C.all fun z => C.all fun t =>
    !(cyc x y z && cyc x y t && cyc x z t && cyc y z t)) = true := by decide +kernel

theorem values : (C.all fun x =>
    ((C.flatMap fun y => C.filter (cyc x y)).length == 5) &&
    (C.all fun y => (C.filter (cyc x y)).length == (if x == y then 1 else 2)))
    = true := by decide +kernel

/-- Forward means the double block points to the singleton block.
d is the bit deleted on the receiving side. -/
def mixed (forward : Bool) (d a b c : Nat) :=
  if a == b then (a == c) == forward else !forward || c != d

theorem twoPairs : (bits.all fun d => bits.all fun a => bits.all fun b =>
    bits.all fun c => bits.all fun e =>
    !(mixed true d a b c && mixed true d a b e &&
      mixed false d c e a && mixed false d c e b)) = true := by decide +kernel

def count (f : Bool) (d c : Nat) :=
  (bits.flatMap fun a => bits.filter fun b => mixed f d a b c).length

theorem hits : (bits.all fun c =>
    (count true 0 c + count true 1 c == 4) &&
    (count false 0 c == 3) && (count false 1 c == 3)) = true := by decide +kernel

theorem numbers :
    (6*136*36 = 17*12^3) ∧ (17^2 > 2*12^2) ∧
    ((8*16)^2 > 18*27^2) := by decide +kernel
#print axioms free
#print axioms values
#print axioms twoPairs
#print axioms hits
#print axioms numbers
end DualExample
