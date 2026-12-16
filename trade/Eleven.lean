import Std

namespace TradeEleven
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
def V := List.range 11
def rows : List Nat := [42,1925,234,981,1000,917,1372,1086,1402,1082,1986]
def old (a b c : Nat) := (rows[(b+11-a)%11]!).testBit ((c+11-a)%11)
def pivot (a b : Nat) := a == b && [0,10,5].contains a
def change (a c : Nat) :=
  if a == 0 then [2,4,10].contains c else
  if a == 10 then [8,6,5].contains c else [1,3,0].contains c
def face (rev : Bool) (a b c : Nat) : Bool :=
  if rev && pivot a b then change a c else if rev && pivot b c then change b a
  else if rev && pivot a c then change a b else old a b c

def table (rev : Bool) := V.map fun a => V.map fun b =>
  V.foldr (fun c m => (face rev a b c).toNat + 2*m) 0
def get (rev : Bool) (a b : Nat) := (table rev)[a]![b]!
def test (r : Bool) (a b c : Nat) : Bool :=
  ((get r a b).testBit c == face r a b c) &&
  ((get r a b).testBit c == (get r c a).testBit b) &&
  ((get r a b).testBit c == (get r b a).testBit c) &&
  (!(get r a b).testBit c || (get r a b &&& get r b c &&& get r a c == 0))

theorem legal : ([false,true].all fun r => V.all fun i =>
    V.all fun j => V.all fun k => test r i j k) = true := by decide +kernel

def mass : List Nat := [2,4,2,1,4,3,0,2,2,2,0]
def value (r : Bool) (w : List Nat) :=
  (V.map fun i => w[i]! * (V.map fun j => w[j]! * (V.map fun k =>
    if face r i j k then w[k]! else 0).sum).sum).sum

theorem witness : mass.sum = 22 ∧ value false (List.replicate 11 2) = 5544 ∧
    value true (List.replicate 11 2) = 5544 ∧ value false mass = 5460 ∧
    value true mass = 5571 ∧ (5544 : Nat) < 5571 := by decide +kernel
#print axioms legal
#print axioms witness
end TradeEleven
