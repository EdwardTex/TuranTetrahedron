import Std
namespace LinkCover
def check (n : Nat) (indep cover graph : List Nat) : Bool :=
  let V := List.range n
  let size := fun (s : Nat) => (V.filter s.testBit).length
  let full := 2^n - 1
  indep.length == n && cover.length == n && graph.length == n &&
  (cover.map size).sum < (indep.map size).sum &&
  V.all fun x =>
    let a := indep[x]!
    let b := cover[x]!
    let rest := full ^^^ (b ||| (1 <<< x))
    let link := fun (y : Nat) => (graph[x]! >>> (n*y)) &&& full
    a ≤ full && b ≤ full && !(a.testBit x) && !(b.testBit x) &&
    V.all fun y =>
      let nbr := link y &&& rest
      (!(a.testBit y) || (link y &&& a) == 0) &&
      (!(rest.testBit y) || V.all fun z =>
        !(nbr.testBit z) || (link z &&& nbr) == 0)
end LinkCover
