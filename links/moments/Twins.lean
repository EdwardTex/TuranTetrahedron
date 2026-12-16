import Std
namespace Twins

def arc (s : List Nat) (i j : Nat) : Bool :=
  (i+s[min (i/3) (j/3)]!)%3 == j%3

def H (s : List Nat) (i j k : Nat) : Bool :=
  !(i%3 == j%3 && i%3 == k%3) &&
  !(arc s i j && arc s i k) &&
  !(arc s j k && arc s j i) &&
  !(arc s k i && arc s k j)

def check (a b c : Nat) :=
  let s := [a,b,c,1]
  let x := 0
  let y := 3 + if a == b then 0 else a
  let outside := (List.range 12).filter fun j => j != x && j != y
  ((List.range 9).filter fun j => j ≥ 3).all (fun j => arc s j x == arc s j y) &&
  outside.all fun i => outside.all fun j => i == j || H s x i j == H s y i j

def signs := [1,2]
theorem rules : (signs.all fun a => signs.all fun b =>
    signs.all fun c => check a b c) = true := by decide +kernel
#print axioms rules
end Twins

namespace Twins
set_option maxHeartbeats 8000000
def triple (s : List Nat) (t r i a : Nat) :=
  let z := 3*t
  let j := 3*i+a
  let d := s[min t r]!
  let y := 3*r+d
  let w := 3*r
  let extra := t < r && t < i && s[min i r]! != d && a+d == 3
  let out := arc s z j
  (!out || !extra) &&
  H s z y j == !(out || extra) &&
  (decide (t ≥ r) || H s z w j == (out || extra))

def tests := [0,1,2]
theorem neighbours : (signs.all fun a => signs.all fun b => signs.all fun c =>
    tests.all fun t => tests.all fun r => tests.all fun i =>
      tests.all fun d => triple [a,b,c] t r i d) = true := by decide +kernel
#print axioms neighbours
end Twins
