import Std
namespace ElevenCover
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
def rows := [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def V := List.range 11
def adj (i : Nat) := rows[i]! &&& (2047 ^^^ (1 <<< i))
def hasLoop (i : Nat) := rows[i]!.testBit i
def used (s : Nat) := V.filter s.testBit
def plain (s : Nat) := ((used s).filter fun i => !(hasLoop i)).length
def isolatedLoops (s : Nat) :=
  ((used s).filter fun i => hasLoop i && (adj i &&& s) == 0).length
def offset (s : Nat) (twice : Bool) :=
  ((used s).filter hasLoop).length + (if twice then isolatedLoops s else 0)
def noEdge (s : Nat) := (used s).all fun i => (adj i &&& s) == 0
def noTriangle (s : Nat) := (used s).all fun i =>
  let n := adj i &&& s
  (used n).all fun j => (n &&& adj j) == 0
def cap (s k : Nat) (twice : Bool) :=
  plain s ≤ k && plain s + offset s twice ≤ k + (s.testBit 0).toNat
def test (s : Nat) := (!(noEdge s) || cap s 3 false) &&
    (!(noTriangle s) || cap s 6 true)

theorem tight :
    noEdge 1045 = true ∧ plain 1045 = 3 ∧ offset 1045 false = 1 ∧
    noTriangle 1087 = true ∧ plain 1087 = 6 ∧ offset 1087 true = 1 := by decide +kernel
def block (k : Nat) := (List.range 64).all fun i => test (64*k+i)
theorem b0 : block 0 = true := by decide +kernel
theorem b1 : block 1 = true := by decide +kernel
theorem b2 : block 2 = true := by decide +kernel
theorem b3 : block 3 = true := by decide +kernel
theorem b4 : block 4 = true := by decide +kernel
theorem b5 : block 5 = true := by decide +kernel
theorem b6 : block 6 = true := by decide +kernel
theorem b7 : block 7 = true := by decide +kernel
theorem b8 : block 8 = true := by decide +kernel
theorem b9 : block 9 = true := by decide +kernel
theorem b10 : block 10 = true := by decide +kernel
theorem b11 : block 11 = true := by decide +kernel
theorem b12 : block 12 = true := by decide +kernel
theorem b13 : block 13 = true := by decide +kernel
theorem b14 : block 14 = true := by decide +kernel
theorem b15 : block 15 = true := by decide +kernel
theorem b16 : block 16 = true := by decide +kernel
theorem b17 : block 17 = true := by decide +kernel
theorem b18 : block 18 = true := by decide +kernel
theorem b19 : block 19 = true := by decide +kernel
theorem b20 : block 20 = true := by decide +kernel
theorem b21 : block 21 = true := by decide +kernel
theorem b22 : block 22 = true := by decide +kernel
theorem b23 : block 23 = true := by decide +kernel
theorem b24 : block 24 = true := by decide +kernel
theorem b25 : block 25 = true := by decide +kernel
theorem b26 : block 26 = true := by decide +kernel
theorem b27 : block 27 = true := by decide +kernel
theorem b28 : block 28 = true := by decide +kernel
theorem b29 : block 29 = true := by decide +kernel
theorem b30 : block 30 = true := by decide +kernel
theorem b31 : block 31 = true := by decide +kernel
#print axioms b31
end ElevenCover
