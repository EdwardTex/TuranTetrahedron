namespace Inlet
def check (n : Nat) (out graph : List Nat) : Bool :=
  let V := List.range n
  let full := 2^n - 1
  out.length == n && graph.length == n && V.all fun x =>
    let a := out[x]!
    let q := (V.filter a.testBit).length
    let i := (V.filter fun y => out[y]!.testBit x).length
    let r := 2*q+i
    a ≤ full && !(a.testBit x) && n/3 ≤ q && q ≤ (n+2)/3 &&
    n - (if n%3 == 0 then 0 else 1) ≤ r && r ≤ n &&
    V.all fun y =>
      !(a.testBit y) ||
        (!out[y]!.testBit x && ((graph[x]! >>> (n*y)) &&& full &&& a) == 0)
end Inlet
