import Std
namespace Quad
set_option maxHeartbeats 8000000

def bits := [0,1]
def masks := [0,1,2,3]
def d (m : Nat) : Int := (m.testBit 1).toNat - (m.testBit 0).toNat
-- At a cyclic letter, a diagonal singleton and the opposite endpoint
-- vectors force two off-diagonal masks with the same sign.
theorem cycleRow : (masks.all fun a => masks.all fun b => masks.all fun c =>
    !(a == 1 || a == 2) || d b + d c != 2*d a || (a == b && a == c)) = true :=
  by decide +kernel

-- For two repeated letters with empty internal tables, a zero off-diagonal
-- forces both loops and the squared distance to be zero.
theorem off : (bits.all fun a => bits.all fun b => bits.all fun x =>
    (2*x < a+b || x == 1 || (a == 0 && b == 0))) = true := by decide +kernel

-- If X and W both admit an off-diagonal on the same states,
-- the alternating 2 by 2 choice produces four faces.
def alternating (x y : Nat) (a b c d : Nat) :=
  (x == 1 && a != c && b != d && y == 1 && a != b && c != d)
theorem square : alternating 1 1 0 1 1 0 = true := by decide

def V := [0,1,2,3]
def out (m i : Nat) := (m / (4^i)) % 4
def legal (m : Nat) := V.all fun i => out m (out m i) != i
def cycle3 (m : Nat) := V.any fun i => out m (out m (out m i)) == i
def cycle4 (m : Nat) := V.all fun i => out m (out m (out m (out m i))) == i
theorem twoBlanks : ((List.range 256).all fun m =>
    !legal m || cycle3 m || cycle4 m) = true := by decide +kernel

-- U = 013, V = 023, T = 123. If V = 1, at most one of U,T occurs.
theorem distinct : (bits.all fun u => bits.all fun v => bits.all fun t =>
    u*v*t != 0 || v == 0 || u+t ≤ 1) = true := by decide +kernel

#print axioms cycleRow
#print axioms off
#print axioms square
#print axioms twoBlanks
#print axioms distinct
end Quad
