import Std

namespace ShoalGrid
set_option maxHeartbeats 8000000
abbrev Pt := List Nat
def C := [0,1,2]
def cells : List (List Pt) :=
  C.flatMap fun i => (List.range (3-i)).flatMap fun j =>
    let k := 3-i-j
    let a := [i,j,k]
    let b := [i+1,j,k-1]
    let c := [i,j+1,k-1]
    let d := [i+1,j+1,k-2]
    if 1 < k then [[a,b,c],[b,c,d]] else [[a,b,c]]

def six (x y z : Pt) (i j k : Nat) :=
  x[i]! * y[j]! * z[k]! + x[i]! * z[j]! * y[k]! +
  y[i]! * x[j]! * z[k]! + y[i]! * z[j]! * x[k]! +
  z[i]! * x[j]! * y[k]! + z[i]! * y[j]! * x[k]!
def rows (strict : Bool) : List (List Nat) :=
  [[0,0,0,18,0,24,0], [0,0,2,10,8,16,4], [0,0,4,14,4,14,5], [2,4,2,4,12,12,5]]
    ++ if strict then [] else [[2,4,4,8,8,10,6], [6,6,6,6,6,6,6]]
def covered (x y z : Pt) : Bool :=
  let strict := x == y && y == z && z != [1,1,1]
  C.any fun i => C.any fun j => C.any fun k =>
    i != j && j != k && k != i &&
    let f := six x y z
    let v := [f i i j,f i i k,f j j i,f j j k,f k k i,f k k j,f i j k]
    (rows strict).any fun r => (v.zip r).all fun ab => ab.1 <= ab.2

def check :=
  cells.length == 9 &&
  cells.all fun t => t.all fun x => t.all fun y => t.all fun z => covered x y z

theorem grid : check = true := by native_decide
#print axioms grid
end ShoalGrid
