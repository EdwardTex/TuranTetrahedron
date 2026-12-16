import Trap
open Trap
namespace Width
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

def menu0 (j : Nat) : List Nat :=
  N 0 j :: (match j with
    | 0 => [21,517,641] | 1 => [1923] | 5 => [693]
    | 6 => [1365] | 10 => [1985] | _ => [])
def menu (i j : Nat) := (menu0 ((j+11-i)%11)).map (fun s => shift s i)

def scan (j : Nat) : Bool :=
  let g := joint j
  let l := loops g
  let n := N 0 j
  size l + use j n ≤ 3 &&
  (List.range 2048).all fun s =>
    !(valid g s && (s &&& l == 0)) ||
      (size s < size n || (size s == size n && (menu0 j).contains s))

def cost (i j s : Nat) :=
  (s.testBit i).toNat + (s.testBit j).toNat
def edge (i j : Nat) :=
  (menu i j).all fun s =>
  ((menu j i).contains s) &&
  (cost i j (N i j) + (if s == N i j then 0 else if i == j then 2 else 1) == cost i j s)

def profit (i j k a b c : Nat) : Int :=
  (if a &&& b &&& c == 0 then 1 else 0) + 2 * (H i j k).toNat -
  ((a.testBit k).toNat + (b.testBit i).toNat + (c.testBit j).toNat : Nat)

def special (i j k a b c : Nat) :=
  i == j && i != k && a != N i j && b == N j k && c == N k i &&
  !(H i j k) && H k k i &&
  (if a == shift 21 i then (k+11-i)%11 == 10
   else if a == shift 517 i then (k+11-i)%11 == 8
   else a == shift 641 i && ((k+11-i)%11 == 6 || (k+11-i)%11 == 8))

def score (j k : Nat) : Bool :=
  (menu 0 j).all fun a => (menu j k).all fun b => (menu k 0).all fun c =>
  let g := profit 0 j k a b c
  let n := [a,b,c].countP (fun s => s != 42)
  (g ≤ 0 || (g == 1 && (special 0 j k a b c || special j k 0 b c a || special k 0 j c a b))) &&
  (j != 0 || k != 0 || g ≤ -(Int.ofNat (n*(n-1)/2)))

theorem localTable :
    (V.all fun j => V.all fun k => edge j k && score j k) = true := by decide +kernel

theorem targets : H 0 6 8 && H 0 6 6 && H 0 8 8 && H 0 10 10 &&
    menu 6 8 == [N 6 8] := by decide +kernel
theorem row0 : scan 0 = true := by decide +kernel
theorem row1 : scan 1 = true := by decide +kernel
theorem row2 : scan 2 = true := by decide +kernel
theorem row3 : scan 3 = true := by decide +kernel
theorem row4 : scan 4 = true := by decide +kernel
theorem row5 : scan 5 = true := by decide +kernel
theorem row6 : scan 6 = true := by decide +kernel
theorem row7 : scan 7 = true := by decide +kernel
theorem row8 : scan 8 = true := by decide +kernel
theorem row9 : scan 9 = true := by decide +kernel
theorem row10 : scan 10 = true := by decide +kernel
#print axioms localTable
#print axioms targets
#print axioms row10
end Width
