import Std
namespace CyclePrice
set_option maxHeartbeats 18000000
set_option maxRecDepth 8000
def V := List.range 11
def bits : List Nat := [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def sub (i j : Nat) := (i+11-j)%11
def H (i j k : Nat) := bits[sub j i]!.testBit (sub k i)
def B (i k t : Nat) := H 0 i t && H 0 k t && H i k t
-- i → 0 → k → i, blocker t; six bits per t, low position first.
def rows : List (List Nat) := [
[3409536, 0, 15035532096, 0, 25773735936, 0, 10223616, 15035532096, 10223616, 25772949696, 2496],
  [0, 159744, 0, 6535497115508736, 39793524832468992, 252588607225724928, 17300577968543760384, 0, 0, 0, 0],
  [15035532096, 0, 105566001954816, 0, 52779785650176, 0, 0, 0, 1649267442624, 12885689856, 102117142429824],
  [0, 4041804743712768, 0, 2680059592704, 0, 432345564479225856, 0, 0, 0, 0, 621773825507328],
  [25773735936, 276417223222886400, 52779785650176, 0, 252254369649524736, 0, 0, 0, 0, 0, 3946696987901952],
  [0, 432688611855433728, 0, 234468656019406848, 0, 10977524091715584, 251756544, 0, 0, 0, 270321530758496256],
  [10223616, 27674338235214987264, 0, 0, 0, 402714624, 0, 235241472, 0, 17293822569505357824, 0],
  [15035532096, 0, 0, 0, 0, 0, 402972672, 17293822569102706176, 2371878912, 27670116110567473344, 0],
  [10223616, 0, 894426940992, 0, 0, 0, 0, 16475750400, 0, 2305843034144636928, 0],
  [25772949696, 0, 12885689856, 0, 0, 0, 28823037615389540352, 27670116110567473344, 2305843024631955456, 14987979559892681472, 0],
  [2496, 0, 63153199120512, 4319019112857600, 6760759560241152, 432411534925234176, 0, 0, 0, 0, 0]
  ]
def fee (i k t : Nat) := (rows[i]![k]! >>> (6*t)) % 64
def slope (v : Nat) := v / 10
def base (v : Nat) := v % 10
def normal (i k : Nat) :=
  let w := V.map (fee i k)
  let a := if H 0 i k then 0 else 3
  (w.map slope).sum == a && (w.map base).sum == 3*a &&
  V.all fun t =>
    (fee i k t == 0 || (B i k t && t != i && t != 0 && t != k)) &&
    fee i k t == fee (sub 0 k) (sub i k) (sub t k)
theorem normalize : (V.all fun i => V.all (normal i)) = true := by decide +kernel

-- All out-neighbor label supports lie in one of the following eight sets.
def tops : List (List Nat) := [[1,4],[1,3,5],[1,5,6],[3,5,10],
  [0,2,4,10],[0,2,8,9],[0,6,7,9],[0,7,8,9]]
def mask (s : List Nat) := (s.map fun i => 1 <<< i).sum
def ok (s : Nat) := V.all fun i =>
  !(s.testBit i) || (s &&& bits[i]! &&& (2047 ^^^ (1 <<< i))) == 0
def supported (s : Nat) := !ok s || (tops.map mask).any fun m => (s &&& m) == s
theorem supports : ((List.range 2048).all supported) = true := by decide +kernel

-- Bound the number of possible fourth vertices of label k by a*n+b,
-- n=m-3. Coefficients of their total charge are ordered high to low.
def load (i t k : Nat) : Nat × Nat × Nat :=
  let a := if H 0 k k then 0 else 1
  let b := if H 0 k k then 1 else 3 - (k == 0).toNat - (k == i).toNat - (k == t).toNat
  let c := slope (fee i k t) + slope (fee t k i)
  let d := base (fee i k t) + base (fee t k i)
  (a*c, a*d+b*c, b*d)
def test (i t : Nat) :=
  !(H 0 i t) || tops.all fun s =>
    let w := s.map (load i t)
    (w.map Prod.fst).sum ≤ 3 && (w.map fun p => p.2.1).sum ≤ 17 &&
      (w.map fun p => p.2.2).sum ≤ 24
theorem prices : (V.all fun i => V.all (test i)) = true := by decide +kernel

def sharpSet : List Nat := [0,2,8,9]
theorem sharp :
    (V.filter (H 0 0)) = [1,3,5] ∧
    (sharpSet.all fun i => !H 0 0 i &&
      (H 0 i i == (i == 8)) && sharpSet.all fun j => i == j || !H 0 i j) = true := by
  decide +kernel
#print axioms normalize
#print axioms supports
#print axioms prices
#print axioms sharp
end CyclePrice

namespace CyclePrice
set_option maxHeartbeats 18000000
-- A second price table for cycles whose arcs have no repeated-target obstruction.
def second : List (List Nat) := [
[33304, 0, 33808, 0, 99328, 0, 0, 33808, 0, 99328, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [33808, 0, 6356992, 0, 4195840, 0, 0, 0, 0, 65560, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [99328, 318767104, 4195840, 0, 138477568, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 4311744512, 0, 0, 0, 16448, 0, 0, 0, 0, 0],
  [33808, 0, 0, 0, 0, 0, 0, 2147483672, 0, 3221226496, 0],
  [0, 0, 0, 0, 0, 0, 0, 77824, 0, 0, 0],
  [99328, 0, 65560, 0, 0, 0, 0, 3221226496, 0, 2147484176, 0],
  [0, 0, 0, 39845888, 0, 538968064, 0, 0, 0, 0, 0]
  ]
def weight (i k t : Nat) := (second[i]![k]! >>> (3*t)) % 8
def regular (i k : Nat) := !(H 0 i k || H i 0 0 || H 0 k k || H k i i)
def checkW (i k : Nat) :=
  (V.map (weight i k)).sum == (if regular i k then 5 else 0) &&
  V.all fun t =>
    (weight i k t == 0 || (B i k t && t != i && t != 0 && t != k)) &&
    weight i k t == weight (sub 0 k) (sub i k) (sub t k)
theorem mass : (V.all fun i => V.all (checkW i)) = true := by decide +kernel
def outside (i k t : Nat) := if k == 0 || k == i then 0 else weight i k t
def testW (i t : Nat) :=
  !(H 0 i t) || tops.all fun s =>
    (s.map fun k => weight i k t + weight t k i).sum ≤ 5 &&
    (s.map fun k => outside i k t + outside t k i).sum ≤ 4
theorem deficit : (V.all fun i => V.all (testW i)) = true := by decide +kernel
theorem volume :
    (V.map fun i => (V.filter (H 0 i)).length).sum = 63 ∧
    (V.filter fun i => H 0 i i).length = 3 := by decide +kernel
#print axioms mass
#print axioms deficit
#print axioms volume
end CyclePrice
