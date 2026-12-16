import Std
namespace Joint
def old : Nat := 30592434052
def new : Nat := 30588238791
def v := List.range 7
def f (n i j k : Nat) : Bool :=
  let x := min i (min j k)
  let z := max i (max j k)
  let y := i+j+k-x-z
  n.testBit (x + y*(y-1)/2 + z*(z-1)*(z-2)/6)
def legal (n : Nat) : Bool :=
  v.all fun l => (List.range l).all fun k =>
    (List.range k).all fun j => (List.range j).all fun i =>
      !(f n i j k && f n i j l && f n i k l && f n j k l)
def count (n : Nat) := ((List.range 35).filter n.testBit).length
def good (i j : Nat) :=
  let w := v.filter fun x => x != i && x != j
  let d := (w.filter (f old i j)).length
  (List.range 128).all fun m =>
    let s := w.filter m.testBit
    s.length ≤ d || m.testBit i || m.testBit j ||
      s.any fun x => s.any fun y => x < y && f old i x y && f old j x y
set_option maxHeartbeats 10000000 in
theorem pairs : (v.all fun j => (List.range j).all fun i => good i j) = true := by
  decide +kernel
theorem improve : legal old = true ∧ legal new = true ∧
    count old = 22 ∧ count new = 23 ∧
    ((List.range 35).filter fun i => old.testBit i && !new.testBit i).length = 2 ∧
    ((List.range 35).filter fun i => new.testBit i && !old.testBit i).length = 3 := by
  decide +kernel
#print axioms pairs
#print axioms improve
end Joint
