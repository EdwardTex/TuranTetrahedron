import Std
namespace Catalogue

abbrev Mat := Array (Array Int)
def tab (n : Nat) (f : Nat → Nat → Int) : Mat :=
  Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => f i.val j.val

-- Eliminate the first pivot. At zero, require that the entire first row vanish.
-- Normalize a nonzero Schur numerator only by a common positive integer.
def psd (a : Mat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let p := a[0]![0]!
    if p < 0 then false
    else if p == 0 then
      (a[0]!.all (· == 0)) && psd (tab n fun i j => a[i+1]![j+1]!) n
    else
      let b := tab n fun i j => p*a[i+1]![j+1]! - a[i+1]![0]!*a[0]![j+1]!
      let g := b.foldl (fun t r => r.foldl (fun z x => Nat.gcd z x.natAbs) t) 0
      psd (b.map fun r => r.map fun x => x / (max g 1 : Nat)) n

def run (n : Nat) (data : Array Nat) (v : Array Int) : Bool := Id.run do
  if n < 3 || data.size != n || v.size != n then return false
  let k : Int := n/3
  let u := List.range n
  let d := tab n fun i j =>
    ((u.filter fun t => data[i]!.testBit (n*j+t)).length : Int)
  let a := tab n fun i j =>
    let both := data[i]! &&& data[j]!
    ((u.map fun r => (u.filter fun s => r < s && both.testBit (n*r+s)).length).sum : Int)
  if !(u.all fun i => u.all fun j => d[i]![j]! == d[j]![i]!) then return false
  let add := tab n fun i j => a[i]![j]! + d[i]![j]!
  let sub := tab n fun i j => a[i]![j]! - if i == j then k else 0
  let m := n-1
  let neg := tab m fun i j => d[i]![m]!+d[j]![m]!-d[i]![j]!-d[m]![m]!-
    (if i == j then 2*k else k)
  if !(psd add n && psd sub n && psd neg m) then return false
  return v.toList.sum == 0 && v.any (· != 0) && u.all fun i =>
    (u.map fun j => a[i]![j]!*v[j]!).sum == k*v[i]! &&
    (u.map fun j => d[i]![j]!*v[j]!).sum == -k*v[i]!

def batch (xs : List (Nat × Array Nat × Array Int)) : Bool :=
  xs.length == 218 && xs.all fun (n,r,v) => run n r v
end Catalogue
