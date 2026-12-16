import Std
namespace Overlap
set_option maxHeartbeats 5000000

def C : List (List Int) := [
  [72,-32,-16,76,32,50,32],
  [-32,152,115,152,0,-21,0],
  [-16,115,116,-43,21,0,21],
  [76,152,-43,152,0,37,0],
  [32,0,21,0,64,43,64],
  [50,-21,0,37,43,75,43],
  [32,0,21,0,64,43,64]]

def val (i j : Nat) : Int := ((C[i]?).getD [])[j]?.getD 0
def rev (i : Nat) := (7-i)%7
def A (i : Nat) := i == 1 || i == 2
def D (i : Nat) := i == 1 || i == 3
def B (i : Nat) := i == 0 || i == 3 || i == 5
def bad (i j : Nat) := (A i && A j) || (D i && D j) || (B i && B j)
def every (f : Nat → Bool) := (List.range 7).all f

theorem price : (every fun i => every fun j => every fun k =>
    decide (val i (rev k) + val j (rev i) + val k (rev j) ≤
      if bad i (rev k) || bad j (rev i) || bad k (rev j) then 216 else 0)) = true := by
  decide +kernel
#print axioms price
end Overlap
