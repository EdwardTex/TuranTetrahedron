import Std
namespace SeedGrid
set_option maxHeartbeats 20000000

-- Mixed differences of a binary table with zero third difference.
def bit (n i : Nat) : Int := ↑((n >>> i) &&& 1 : Nat)
def triangle (x y z : Int) : Bool :=
  x == 0 || y == 0 || z == 0 || (x.natAbs == 1 && y.natAbs == 1 && z.natAbs == 1)
def corner (n : Nat) : Bool :=
  let w := bit n
  let x := w 3 - w 1 - w 2 + w 0
  let y := w 5 - w 1 - w 4 + w 0
  let z := w 6 - w 2 - w 4 + w 0
  let t := w 7 - w 6 - w 5 - w 3 + w 1 + w 2 + w 4 - w 0
  t != 0 || (x.natAbs ≤ 2 && y.natAbs ≤ 2 && z.natAbs ≤ 2 && triangle x y z)

theorem corners : (List.range 256).all corner = true := by decide +kernel
#print axioms corners

-- r=4. For B = [[a,b],[c,d]], C = [[0,e],[e,0]],
-- the correction is (integer)/det B + e*(integer)/(det B)^2.
def range5 : List Int := [-2,-1,0,1,2]
def block (a b c d e : Int) : Bool :=
  let k := (a*d-b*c).natAbs
  !triangle a b e || !triangle c d e || k == 0 ||
  if e == 0 then k ≤ 8 else
    (k*k ≤ 8 || ((a == 0 && d == 0) || (b == 0 && c == 0)) && k ≤ 8)

theorem blocks :
    (range5.all fun a => range5.all fun b => range5.all fun c =>
      range5.all fun d => range5.all fun e => block a b c d e) = true := by
  decide +kernel
#print axioms blocks

-- A grid step larger than the interval above 5/9.
def gap (m d : Nat) : Bool :=
  (m^3*d*5/9 + 1)*1000000 > m^3*d*557249

theorem grid : ([1,2,3].all fun m =>
    (List.range 8).all fun k => gap m (k+1)) = true := by decide +kernel
#print axioms grid

-- Binary probabilities with a common arbitrary bias. A nonzero row sum
-- fixes a denominator <= 2m; the stationary value has denominator <= 4m.
theorem bias : ([1,2,3].all fun m =>
    (List.range (4*m)).all fun k => gap m (k+1)) = true := by decide +kernel
#print axioms bias
end SeedGrid

namespace Obstruction
-- Only the triples transversal to three fixed groups.
def base (i j k : Nat) : Bool :=
  (i != j && j != k && i != k) ||
  (i == j && k == (i+1)%3) ||
  (j == k && i == (j+1)%3) ||
  (k == i && j == (k+1)%3)

def points := List.range 3
def states := List.range 66
def mass (i j k : Nat) := if base i j k then 66 else if i == j && j == k then 1 else 0
def sliceOK (i : Nat) : Bool :=
  let sum := fun f : Nat → Nat → Nat =>
    (points.map fun j => (points.map fun k => f j k).sum).sum
  sum (mass i) == 331 && sum (fun j k => mass j i k) == 331 &&
  sum (fun j k => mass j k i) == 331

theorem slices : (points.all sliceOK &&
  states.all fun a => (states.filter (fun b => a == b)).length == 1) = true := by
  decide +kernel
theorem gap : 5*594 < 331*9 ∧
    331*394408885067163152 < 219783668420166481*594 := by decide +kernel
#print axioms slices
#print axioms gap
end Obstruction
