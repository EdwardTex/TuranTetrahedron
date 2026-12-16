import Std
namespace Trap
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
def V := List.range 11
def row : List Nat := [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def shift (s k : Nat) := ((s <<< k) ||| (s >>> (11-k))) &&& 2047
def N (i j : Nat) := shift (row[(j+11-i)%11]!) i
def H (i j k : Nat) := (N i j).testBit k
def size (s : Nat) := (V.filter fun i => s.testBit i).length
def joint (j : Nat) := V.map fun x => N 0 x &&& N j x
def loops (g : List Nat) := V.foldl (fun b i =>
  if g[i]!.testBit i then b ||| (1 <<< i) else b) 0
def valid (g : List Nat) (s : Nat) := V.all fun i =>
  !s.testBit i || ((s &&& g[i]! &&& (2047 ^^^ (1 <<< i))) == 0)
def use (j s : Nat) := (s.testBit 0).toNat + (s.testBit j).toNat
def ok (j : Nat) (g : List Nat) (l t s : Nat) : Bool :=
  if s == t || !(valid g s) then true else
  let b := s &&& (2047 ^^^ l)
  let k := size b
  let r := size t
  k ≤ r && 3*k + size (s &&& l) + use j t < 3*r + use j b
def test (j : Nat) : Bool :=
  let g := joint j
  let l := loops g
  let t := N 0 j
  valid g t && (t &&& l == 0) && (List.range 2048).all (ok j g l t)

theorem table : (V.all fun i => V.all fun j => V.all fun k =>
    H i j k == H j i k && H i j k == H j k i &&
    H i j k == H ((i+1)%11) ((j+1)%11) ((k+1)%11)) = true := by decide +kernel

theorem saturated : (V.all fun j => V.all fun k =>
    H 0 j k == (N 0 j &&& N 0 k &&& N j k == 0)) = true := by decide +kernel

theorem degrees : V.map (fun j => size (N 0 j)) = [3,6,5,7,6,6,6,6,7,5,6] := by
  decide +kernel

theorem affine {m k r u v t : Nat} (hm : 3 ≤ m) (hk : k ≤ r)
    (h : 3*k+u+t < 3*r+v) : m*k+u+t < m*r+v := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hm
  rw [hn,Nat.add_mul,Nat.add_mul]
  have := Nat.mul_le_mul_left n hk
  omega

theorem gain {m a : Nat} (hm : 7 ≤ m) (ha : m ≤ a+4) : 2 < a := by omega

#print axioms table
#print axioms saturated
#print axioms degrees
#print axioms affine
#print axioms gain
theorem direction0 : test 0 = true := by decide +kernel
#print axioms direction0
theorem direction1 : test 1 = true := by decide +kernel
#print axioms direction1
theorem direction2 : test 2 = true := by decide +kernel
#print axioms direction2
theorem direction3 : test 3 = true := by decide +kernel
#print axioms direction3
theorem direction4 : test 4 = true := by decide +kernel
#print axioms direction4
theorem direction5 : test 5 = true := by decide +kernel
#print axioms direction5
end Trap
