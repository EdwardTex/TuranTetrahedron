import Std
namespace Grove

-- The i-th integer is the row-major binary adjacency matrix of L_i.
def check (n : Nat) (rows : Array Nat) (x y k c : Nat) : Bool :=
  let V := List.range n
  let full := (1 <<< n) - 1
  let nbr := fun i j => (rows[i]! >>> (n*j)) &&& full
  let deg := fun i j => (V.filter (nbr i j).testBit).length
  let S := V.filter (fun v => v != x && !c.testBit v)
  let C := V.filter c.testBit
  let s := full ^^^ (c ||| (1 <<< x))
  rows.size == n && x < n && y < n && x != y && c ≤ full && !c.testBit x &&
    deg x y == k && (V.all fun i => V.all fun j => i >= j || k ≤ deg i j) &&
    ((C.map fun i => (C.filter fun j => i < j && !(nbr x i).testBit j).length).sum ≤ 1) &&
    S.all fun i => S.all fun j =>
      !(nbr x i).testBit j || ((nbr x i &&& nbr x j &&& s) == 0)
end Grove
