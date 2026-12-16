import Std
namespace Bipartite
set_option maxHeartbeats 6000000
def check (n skip : Nat) (o c g : List Nat) : Bool :=
  let V := List.range n
  let all := 2^n - 1
  (skip ≤ all && (V.filter skip.testBit).length ≤ 1) &&
  o.length == n && c.length == n && g.length == n &&
  V.all fun i =>
    let out := o[i]!
    let d := (V.filter out.testBit).length
    let inc := V.foldl (fun s j => if o[j]!.testBit i then s ||| (1 <<< j) else s) 0
    let rem := all ^^^ (inc ||| skip ||| (1 <<< i))
    let left := c[i]!
    let right := rem ^^^ left
    let graph := g[i]!
    out ≤ all && !(out.testBit i) && (out &&& inc) == 0 &&
    n/3 ≤ d && d ≤ (n+2)/3 && (left &&& rem) == left &&
    V.all fun j =>
      let row := graph >>> (n*j)
      (!(out.testBit j) || (row &&& out) == 0) &&
      (!(left.testBit j) || (row &&& left) == 0) &&
      (!(right.testBit j) || (row &&& right) == 0)
end Bipartite
