import Std
namespace RingSeven
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

def weight (s : Nat) := ((List.range 7).filter (fun i => s.testBit i)).length
def good (g : List Nat) (s : Nat) : Bool :=
  (List.range 7).all fun i => !(s.testBit i) || ((s &&& g[i]!) == 0)
def maximum (g : List Nat) (t : Nat) : Bool :=
  good g t && (List.range 128).all (fun s => !(good g s) || (weight s ≤ weight t))
def row : List Nat := [48,84,54,120,15,77,42]
def shift (s k : Nat) : Nat := ((s <<< k) ||| (s >>> (7-k))) &&& 127
def h (i j : Nat) := shift (row[(j+7-i)%7]!) i
def common (k : Nat) := (List.range 7).map fun i => h 0 i &&& h k i
def triple (i j k : Nat) := (h i j).testBit k
theorem cyclic : ((List.range 7).all fun i =>
    ((List.range 7).all fun j =>
      ((List.range 7).all fun k =>
        (triple i j k == triple j k i) && (triple i j k == triple j i k)))) = true := by
  decide +kernel
theorem units : ((List.range 7).map fun i => weight (h 0 i)) = [2,3,4,4,4,4,3] := by
  decide +kernel
theorem gap : triple 0 1 2 = true ∧ triple 1 1 0 = false ∧ triple 0 0 1 = false ∧
    triple 1 1 2 = false ∧ triple 2 2 1 = false := by decide +kernel
theorem d0 : maximum (common 0) (h 0 0) = true := by decide +kernel
theorem d1 : maximum (common 1) (h 0 1) = true := by decide +kernel
theorem d2 : maximum (common 2) (h 0 2) = true := by decide +kernel
theorem d3 : maximum (common 3) (h 0 3) = true := by decide +kernel
#print axioms cyclic
#print axioms units
#print axioms gap
#print axioms d0
#print axioms d1
#print axioms d2
#print axioms d3
end RingSeven
