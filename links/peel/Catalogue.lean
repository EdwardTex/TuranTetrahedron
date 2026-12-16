import Std
namespace Peel

def extend (n x g k s : Nat) : List Nat → Bool
  | [] => (s ||| (1 <<< x)) == (1 <<< n) - 1
  | y :: ys =>
    let b := 1 <<< y
    let r := (g >>> (y*n)) &&& s
    y != x && y < n && (b &&& s == 0) &&
    k ≤ ((List.range n).filter (fun z => s.testBit z && !r.testBit z)).length + 1 &&
    extend n x g k (s ||| b) ys

def check (n x g a b : Nat) (ys : List Nat) : Bool :=
  let k := n/3
  let V := List.range n
  let s := a ||| b
  let row := fun y => (g >>> (y*n)) &&& s
  s < 1 <<< n && a &&& b == 0 && !s.testBit x &&
  (V.filter a.testBit).length == k && (V.filter b.testBit).length == k &&
  (V.all fun y => (!a.testBit y || row y == b) && (!b.testBit y || row y == a)) &&
  extend n x g k s ys
    -- The root must be omitted, including in the threshold calculation.
end Peel
