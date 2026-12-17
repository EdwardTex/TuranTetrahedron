import Expand
namespace Mesh

-- r[a] is the bitset of subsets no heavier than a.
def shift (n : Nat) (r : Row) (a b : Nat) : Row := Id.run do
  let u := a &&& (a ^^^ b)
  let v := b &&& (a ^^^ b)
  let mut w := r
  for c in [0:bit n] do
    if c &&& (u ||| v) == 0 then
      w := w.set! (u ||| c) (w[u ||| c]! ||| bit (v ||| c))
  return w

def independent (n : Nat) (l : Row) (i j s : Nat) : Bool :=
  (List.range n).all fun k => !s.testBit k || (l[i*n+k]! &&& l[j*n+k]! &&& s) == 0

def impossible (n : Nat) (l : Row) : Bool := Id.run do
  let m := bit n
  let mut r := ((List.range m).map bit).toArray
  for i in [0:n] do
    r := shift n r (bit i) 0
    for j in [i:n] do
      let a := l[i*n+j]!
      for s in [1:m] do
        if !r[a]!.testBit s && independent n l i j s then r := shift n r a s
  for k in [0:m] do
    for i in [0:m] do
      if r[i]!.testBit k then r := r.set! i (r[i]! ||| r[k]!)
  for i in [0:m] do
    for j in [0:m] do
      if i != j && r[i]!.testBit j then r := shift n r i j
  return r[0]! != 1

def verified : Bool :=
  bases.length == 152 && allSchemes.length == 1043 &&
  totals.1 == #[5,16327,290502] && totals.2.map Prod.fst == [7,7,6,6,6] &&
  totals.2.all (fun (n,l) => impossible n l)
end Mesh
