import Std
namespace CoreFDF
def check (n skip : Nat) (o g : List Nat) : Bool :=
  let V := List.range n
  let all := 2^n - 1
  let S := all ^^^ skip
  let W := V.filter S.testBit
  let inc := V.map fun i =>
    W.foldl (fun s j => if o[j]!.testBit i then s ||| (1 <<< j) else s) 0
  let blank := V.map fun i => S &&& (all ^^^ (inc[i]! ||| o[i]! ||| (1 <<< i)))
  (skip ≤ all && (V.filter skip.testBit).length ≤ 1) &&
  o.length == n && g.length == n &&
  (V.all fun i => (S.testBit i || o[i]! == 0) &&
    (o[i]! &&& S) == o[i]! && !(o[i]!.testBit i) && (o[i]! &&& inc[i]!) == 0) &&
  W.all fun i =>
    (W.filter blank[i]!.testBit).length ≤ (W.filter o[i]!.testBit).length &&
    W.all fun j =>
      let ban := fun (x y : Nat) =>
        (if o[x]!.testBit y then o[x]! else 0) |||
        (if blank[x]!.testBit y then blank[x]! else 0)
      let forbidden := ban i j ||| ban j i ||| (inc[i]! &&& inc[j]!) |||
        (blank[i]! &&& blank[j]!) ||| (1 <<< i) ||| (1 <<< j)
      i == j || ((g[i]! >>> (n*j)) &&& S) == (S &&& (all ^^^ forbidden))
end CoreFDF
