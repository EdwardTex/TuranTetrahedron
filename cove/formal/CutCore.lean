import Lean
namespace Tide
namespace Slice
abbrev V := Fin 7
def index (i j k : V) : Nat :=
  let a := min i.val (min j.val k.val)
  let c := max i.val (max j.val k.val)
  let b := i.val+j.val+k.val-a-c
  c*(c-1)*(c-2)/6 + a*(2*c-1-a)/2 + b - a - 1
def coords (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun k =>
    (List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j =>
        if i < j ∧ j < k then some (i,j,k) else none
def part (k m : Nat) (a b c : V) :=
  if a = b ∨ b = c ∨ a = c then 0 else
  if index a b c / 7 = k then (m.testBit (index a b c % 7)).toNat else 0
def lut {n : Nat} (p : Fin n → V) (k : Nat) : Vector Nat 128 :=
  Vector.ofFn fun m => (coords n).foldr (fun t acc =>
    part k m.val (p t.1) (p t.2.1) (p t.2.2) + 2*acc) 0
structure Tables where
  a : Vector Nat 128
  b : Vector Nat 128
  c : Vector Nat 128
  d : Vector Nat 128
  e : Vector Nat 128
@[noinline] def prepare {n : Nat} (p : Fin n → V) : Tables :=
  ⟨lut p 0, lut p 1, lut p 2, lut p 3, lut p 4⟩
@[inline] def piece (a : Vector Nat 128) (m : Nat) : Nat :=
  a[m%128]'(Nat.mod_lt _ (by decide))
@[inline] def read (t : Tables) (m : Nat) : Nat :=
  piece t.a m + piece t.b (m >>> 7) + piece t.c (m >>> 14) +
  piece t.d (m >>> 21) + piece t.e (m >>> 28)
end Slice
@[inline] def cut {n : Nat} (p : Fin n → Fin 7) (m : Nat) : Nat :=
  Slice.read (Slice.prepare p) m
end Tide
