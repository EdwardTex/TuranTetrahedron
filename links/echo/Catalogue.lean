import Std
namespace Echo

def check (n score : Nat) (d g : Array Nat) : Bool :=
  let v := List.range n
  let full := 2^n - 1
  let sel := fun i j => d[i]!.testBit j
  let price := fun i => (v.map fun j =>
    if sel i j then (if sel j i then 2 else 3) else 0).sum
  g.size == n && d.size == n && (v.map price).sum == score &&
    v.all fun i =>
      let s := d[i]!
      s ≤ full && !sel i i && v.all fun j =>
        !sel i j || ((g[i]! >>> (n*j)) &&& s == 0)
end Echo
