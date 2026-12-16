import Std

namespace Diagonal
set_option maxHeartbeats 5000000
def I : List Nat := [0,1,2]
-- A cell stores two masks in the coordinates of B and C.
abbrev Cell := Nat × Nat
abbrev Row := List Cell
def cell (i j : Nat) (w : Cell) : Bool :=
  I.all fun b => I.all fun c =>
    !(w.1.testBit b && w.2.testBit c) ||
       (i+b+c)%3 == 0 || (j+b+c)%3 == 0

def options (i j : Nat) : List Cell :=
  let m := [1,2,3,4,5,6]
  (m.flatMap fun a => m.map fun b => (a,b)).filter (cell i j)
def line (ms : List Nat) :=
  I.all fun b =>
    let d := (ms.filter fun m => m.testBit b).length
    d == 1 || d == 2
def both (r : Row) := line (r.map Prod.fst) && line (r.map Prod.snd)
def rows (i : Nat) : List Row :=
  (options i 0).flatMap fun a => (options i 1).flatMap fun b =>
    ((options i 2).map fun c => [a,b,c]).filter both

def ok (a b c : Row) :=
  I.all (fun j => both [a[j]!, b[j]!, c[j]!])

def fixed (a b c : Row) : Bool :=
  let u := a[0]!
  let v := b[1]!
  let w := c[2]!
  (u.1 == v.1 && v.1 == w.1) || (u.2 == v.2 && v.2 == w.2)

def check :=
  I.all (fun i => (rows i).length == 69) &&
  (rows 0).all fun a => (rows 1).all fun b =>
    (rows 2).all fun c => fixed a b c || !(ok a b c)

theorem dichotomy : check = true := by native_decide
#print axioms dichotomy
end Diagonal
