import Std
namespace Socket
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def V := List.range 21
def out := [1,2,4,12,14,15,18]
def seeds : List (Nat × Nat) :=
  [(1,3),(1,5),(1,9),(1,10),(1,11),(1,13),(1,16),(1,17),(1,19),
   (2,5),(2,6),(2,7),(2,8),(2,11),(2,16),(2,17),(3,8),(3,10),
   (3,12),(3,13),(3,14),(3,16),(4,8),(4,10),(4,11),(4,13),
   (5,12),(6,12),(6,13),(6,14),(7,14)]

def off (i j : Nat) := (21+j-i)%21
def root (i j k : Nat) :=
  let a := off i j
  let b := off i k
  seeds.contains (min a b,max a b)

def face (i j k : Nat) : Bool :=
  if i == j then out.contains (off i k)
  else if i == k then out.contains (off i j)
  else if j == k then out.contains (off j i)
  else root i j k || root j i k || root k i j

def a := [0,2,6,9,10,13,14,17,19,20]
def b := [2,6,7,8,9,11,17,19,20]

-- Three distinct physical vertices. Type 21 denotes an active copy of type 0.
def edit (i j k : Nat) : Bool :=
  let t := [i,j,k]
  if t.contains 21 && t.contains 4 then
    !(i == 4 && j == 21 && k == 21) && a.contains ((i+j+k-25)%21)
  else if t.contains 21 && t.contains 5 then b.contains ((i+j+k-26)%21)
  else face (i%21) (j%21) (k%21)

def free (U : List Nat) (f : Nat → Nat → Nat → Bool) :=
  U.all fun i => U.all fun j => i > j || U.all fun k =>
    j > k || !f i j k || U.all fun l =>
      k > l || !(f i j l && f i k l && f j k l)

def rows := V.map fun i => (V.filter (face 0 i)).length
def simple := V.map fun i => (V.filter fun j =>
  i != 0 && j != 0 && i != j && face 0 i j).length

theorem data : rows = [7,10,10,10,10,9,10,10,10,10,9,9,10,10,10,10,9,10,10,10,10] ∧
    simple = [0,9,9,9,9,9,9,9,10,9,9,9,9,10,9,9,9,9,9,9,9] ∧
    face 0 10 11 = true ∧ out.contains 1 = true ∧
    out.contains 10 = false ∧ out.contains 11 = false := by native_decide

theorem legal : free V face = true ∧ free (List.range 22) edit = true := by native_decide

def compatible (j : Nat) (s : List Nat) :=
  s.all fun x => s.all fun y => !(face 0 x y && face j x y)
theorem shared :
    compatible 4 a = true ∧ compatible 5 b = true ∧
    a.length = 10 ∧ b.length = 9 ∧ a.contains 0 = true ∧
    a.contains 4 = false ∧ a.contains 5 = false ∧ b.contains 0 = false ∧
    b.contains 4 = false ∧ b.contains 5 = false ∧ face 0 4 5 = true := by native_decide

def link : Nat → List Nat → Bool → Bool
  | 0, _, bad => !bad
  | r+1, xs, bad => xs.all fun x =>
      link r (xs.filter fun y => x < y && !face 0 x y) (bad || !out.contains x)

theorem gap : link 6 (V.drop 1) false = true ∧
    (out.all fun i => out.all fun j => i ≥ j || !face 0 i j) = true := by native_decide

-- An independent support, possibly containing singleton (loop) classes.
-- Check its size and its capacity at m = 2. Every slope is at most the size.
def search (i d : Nat) : Nat → List Nat → Nat → Nat → Bool
  | 0, _, k, cap => k ≤ d && cap ≤ 2*d - (out.contains i || out.contains (off i 0)).toNat
  | r+1, xs, k, cap =>
    k ≤ d && cap ≤ 2*d - (out.contains i || out.contains (off i 0)).toNat &&
    xs.all fun x =>
      let loop := face 0 x x && face i x x
      let w := if loop then 1 else 2 - (x == 0).toNat - (x == i).toNat
      search i d r (xs.filter fun y => x < y && !(face 0 x y && face i x y)) (k+1) (cap+w)

theorem single : ((List.range 11).all fun i =>
    search i (V.filter (face 0 i)).length 21 V 0 0) = true := by native_decide

#print axioms legal
#print axioms single
#print axioms data
#print axioms shared
#print axioms gap
end Socket
