import Std
namespace Eleven
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def weight (s : Nat) := ((List.range 11).filter (fun i => s.testBit i)).length
def good (g : List Nat) (s : Nat) : Bool :=
  (List.range 11).all fun i => !(s.testBit i) || ((s &&& g[i]!) == 0)
def maximum (k : Nat) (g : List Nat) (t : Nat) : Bool :=
  good g t && (List.range 2048).all (fun s => !(good g s) || (weight s < weight t) || ((weight s == weight t) && ((s == t) || s.testBit 0 != t.testBit 0 || s.testBit k != t.testBit k)))
def row : List Nat := [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def shift (s k : Nat) : Nat := ((s <<< k) ||| (s >>> (11-k))) &&& 2047
def h (i j : Nat) := shift (row[(j+11-i)%11]!) i
def common (k : Nat) := (List.range 11).map fun i => h 0 i &&& h k i
def triple (i j k : Nat) := (h i j).testBit k
theorem cyclic : ((List.range 11).all fun i =>
    ((List.range 11).all fun j =>
      ((List.range 11).all fun k =>
        (triple i j k == triple j k i) && (triple i j k == triple j i k)))) = true := by
  decide +kernel

theorem units : ((List.range 11).map fun i => weight (h 0 i)) = [3,6,5,7,6,6,6,6,7,5,6] := by
  decide +kernel
theorem gap : triple 0 2 6 = true ∧ triple 2 2 0 = false ∧ triple 0 0 2 = false ∧
    triple 2 2 6 = false ∧ triple 6 6 2 = false := by decide +kernel
theorem d0 : maximum 0 (common 0) (h 0 0) = true := by decide +kernel
theorem d1 : maximum 1 (common 1) (h 0 1) = true := by decide +kernel
theorem d2 : maximum 2 (common 2) (h 0 2) = true := by decide +kernel
theorem d3 : maximum 3 (common 3) (h 0 3) = true := by decide +kernel
theorem d4 : maximum 4 (common 4) (h 0 4) = true := by decide +kernel
theorem d5 : maximum 5 (common 5) (h 0 5) = true := by decide +kernel
#print axioms cyclic
#print axioms units
#print axioms gap
#print axioms d0
#print axioms d1
#print axioms d2
#print axioms d3
#print axioms d4
#print axioms d5
end Eleven
