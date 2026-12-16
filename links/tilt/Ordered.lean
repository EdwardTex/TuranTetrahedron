import Std

namespace Shoal
set_option maxHeartbeats 2000000
def C := [0,1,2]
def hit (m a b c : Nat) : Bool :=
  m.testBit (4*a+2*b+c)
def pairOK (m : Nat) : Bool :=
  let d := [0,1]
  !hit m 0 0 0 && !hit m 1 1 1 &&
  d.all fun i => d.all fun j => d.all fun k => d.all fun l =>
    !(hit m i j k && hit m i j l && hit m i k l && hit m j k l)

-- Three masks for 01,02,12, with 0 and 1 denoting the smaller/larger symbol.
structure Table where
  u : Nat
  v : Nat
  w : Nat

def get (p : Table) (a b c : Nat) : Bool :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  let m := if hi == 1 then p.u else if lo == 0 then p.v else p.w
  hit m (if a == hi then 1 else 0) (if b == hi then 1 else 0) (if c == hi then 1 else 0)

abbrev Word := Nat × Nat × Nat
def rainbow (u : Word) :=
  u.1 != u.2.1 && u.1 != u.2.2 && u.2.1 != u.2.2
def words := C.flatMap fun i => C.flatMap fun j => C.map fun k => (i,j,k)
def rain := words.filter rainbow
def patterns :=
  C.flatMap fun i => C.flatMap fun j => C.flatMap fun k => C.map fun l =>
    [(i,j,k), (i,j,l), (i,k,l), (j,k,l)]
def mixed := patterns.filter fun r => (r.filter rainbow).length == 2

-- Subsets in order of decreasing cardinality
def size (s : Nat) := ((List.range 6).filter s.testBit).length
def subsets := (List.range 64).mergeSort fun a b => size a >= size b
def restrictions (p : Table) : List Nat :=
  mixed.filterMap fun r =>
    if r.all (fun t => rainbow t || get p t.1 t.2.1 t.2.2) then
      some ((r.filter rainbow).foldl (fun z t => z ||| 2^(rain.idxOf t)) 0)
    else none
def bound (p : Table) : Nat :=
  let rs := restrictions p
  let s := subsets.find? fun a => rs.all fun r => (r &&& a) != r
  size (s.getD 63)

def lower (m : Nat) := ([1,2,4].filter m.testBit).length
def upper (m : Nat) := ([3,5,6].filter m.testBit).length
def price (p : Table) : Bool :=
  let a := lower p.u
  let b := lower p.v
  let c := upper p.u
  let d := lower p.w
  let e := upper p.v
  let f := upper p.w
  let r := bound p
  18*d+24*f ≤ 84 &&
  2*c+10*d+8*e+16*f+4*r ≤ 88 &&
  4*c+14*d+4*e+14*f+5*r ≤ 86 &&
  2*a+4*b+2*c+4*d+12*e+12*f+5*r ≤ 89 &&
  2*a+4*b+4*c+8*d+8*e+10*f+6*r ≤ 90 &&
  a+b+c+d+e+f+r ≤ 15

def check :=
  let l := (List.range 256).filter pairOK
  l.length == 32 && mixed.length == 36 && rain.length == 6 &&
    l.all fun u => l.all fun v => l.all fun w => price ⟨u,v,w⟩

theorem prices : check = true := by native_decide
#print axioms prices
end Shoal
