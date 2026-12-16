namespace Lagoon
def check (n i j k x lo : Nat) (H : List Nat) : Bool :=
  let V := List.range n
  let U := V.filter fun u => u != i && u != j && u != k
  let N := fun a b : Nat => (H[a]! >>> (n*b)) &&& (2^n-1)
  let d := fun a b : Nat => (V.filter (N a b).testBit).length
  H.length == n && i < n && j < n && k < n && (N i j).testBit k && U.contains x &&
    (N i x &&& N j x) == 0 &&
    (V.all fun a => V.all fun b => 3*d a b < 2*n) &&
    U.all fun y =>
      let s := d i y + d j y + d k y
      lo ≤ s && s ≤ lo+1 && U.all fun z =>
        let a := (N i y).testBit z
        let b := (N j y).testBit z
        let c := (N k y).testBit z
        z == y || ((a || b || c) && !(a && b && c))
end Lagoon
