import Trap
open Trap

namespace Cut
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

def side : List Nat := [0,1,4,7,9]
def move (i : Nat) := [9,10,2,3,2,5,6,5,8,5,10][i]!
def delta (i : Nat) : Int := [-1,-1,1,0,-1,2,0,-1,0,0,1][i]!

theorem transport :
    (V.all fun i =>
     ((V.filter fun j => move j == i).length : Int) == 1 + delta i &&
     (side.contains i || move i == i)) = true := by decide +kernel

theorem unchanged :
    (side.all fun i => side.all fun j => side.all fun k =>
     H i j k == H (move i) (move j) (move k)) = true := by decide +kernel

def tri (f g h : Nat → Int) : Int :=
  (V.map fun i => (V.map fun j => (V.map fun k =>
    if H i j k then f i * g j * h k else 0).sum).sum).sum

def diag (f g : Nat → Int) : Int :=
  (V.map fun i => (V.map fun j =>
    if H i i j then f i * g j else 0).sum).sum

def one (_ : Nat) : Int := 1

theorem counts :
    tri one one one = 693 ∧ tri delta one one = 0 ∧
    tri delta delta one = -12 ∧ tri delta delta delta = 42 ∧
    diag one one = 33 ∧ diag delta one = 0 ∧
    diag one delta = 0 ∧ diag delta delta = 0 ∧
    (V.all fun i => !(H i i i)) = true := by decide +kernel

#print axioms transport
#print axioms unchanged
#print axioms counts
end Cut
