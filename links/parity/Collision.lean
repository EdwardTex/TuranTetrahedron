import Std

namespace Collision
set_option maxHeartbeats 5000000
def I : List Nat := [0,1,2]
-- A cell stores two masks in the coordinates of B and C.
abbrev Cell := Nat × Nat
abbrev Row := List Cell
def weight (m : Nat) := (I.filter fun a => m.testBit a).length
def cell (i j : Nat) (w : Cell) : Bool :=
  weight w.1 + weight w.2 == (if i == j then 2 else 3) &&
  I.all fun b => I.all fun c =>
    !(w.1.testBit b && w.2.testBit c) ||
       (i+b+c)%3 == 0 || (j+b+c)%3 == 0

def options (i j : Nat) : List Cell :=
  let m := [1,2,3,4,5,6]
  (m.flatMap fun a => m.map fun b => (a,b)).filter (cell i j)
def line (ms : List Nat) :=
  (ms.map weight).sum == 4 && I.all fun b =>
    let d := (ms.filter fun m => m.testBit b).length
    d == 1 || d == 2
def both (r : Row) := line (r.map Prod.fst) && line (r.map Prod.snd)
def rows (i : Nat) : List Row :=
  (options i 0).flatMap fun a => (options i 1).flatMap fun b =>
    ((options i 2).map fun c => [a,b,c]).filter both

def ok (a b c : Row) :=
  (I.all fun j => both [a[j]!, b[j]!, c[j]!]) &&
  I.all fun j =>
    let r := a++b++c
    (r.filter fun u => u.1.testBit j).length == 4 &&
    (r.filter fun u => u.2.testBit j).length == 4

def check :=
  I.all (fun i => (rows i).length == 18) &&
  (rows 0).all fun a => (rows 1).all fun b =>
    (rows 2).all fun c => !(ok a b c)

theorem incompatible : check = true := by decide +kernel
#print axioms incompatible
end Collision
