import Std
namespace TwoLetters
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def bin := [0,1]
def tri := [0,1,2]
def bit (m a b c : Nat) : Int := if m.testBit (4*a+2*b+c) then 1 else 0

def left (m : Nat) := bit m 1 0 0 + bit m 0 1 0 - bit m 1 1 0
def right (m : Nat) := bit m 0 1 0 + bit m 0 0 1 - bit m 0 1 1
def mix (m : Nat) := bit m 1 0 0 + bit m 0 0 1 - bit m 1 0 1

def free (s : List Nat) (f : Nat → Nat → Nat → Bool) :=
  s.all fun a => s.all fun b => s.all fun c =>
  s.all fun d => s.all fun e => s.all fun g =>
    !(f a b d && f a c e && f b c g && f d e g)

def ok (m : Nat) : Bool :=
  let t := bit m
  let x := left m
  let y := right m
  t 0 0 0 == 0 && t 1 1 1 == 0 &&
  t 1 0 0 + t 0 1 0 + t 0 0 1 == t 0 1 1 + t 1 0 1 + t 1 1 0 &&
  0 ≤ x && 0 ≤ y && mix m ^ 2 ≤ x*y &&
  free bin (fun i j k => t i j k == 1)

def active := [12,34,36,48,60,68,102]

theorem binary : (List.range 256).filter ok = 0 :: active := by decide +kernel
#print axioms binary

-- Reconstruct the six rainbow entries twice by polarization.
def two (p : Array Nat) (i j : Nat) : Nat :=
  if i == j then 0 else p[i+j-1]!
def triple (p : Array Nat) (a b c : Nat) : Bool :=
  let x := fun i j => left (two p i j)
  let y := fun i j => right (two p i j)
  let t := fun i j k =>
    let l := min i (min j k)
    let h := max i (max j k)
    bit (two p l h) (min (i-l) 1) (min (j-l) 1) (min (k-l) 1)
  let l := 2*t a c c + 2*t c b c - x a c - x b c + x a b
  let r := 2*t a b a + 2*t a a c - y a b - y a c + y b c
  l == r && (l == 0 || l == 2)

def three (p : Array Nat) : Bool :=
  let t := fun i j k =>
    let l := min i (min j k)
    let h := max i (max j k)
    bit (two p l h) (min (i-l) 1) (min (j-l) 1) (min (k-l) 1)
  let x := fun i j => left (two p i j)
  let f := fun a b c =>
    2*t a c c + 2*t c b c - x a c - x b c + x a b == 2
  !(tri.all fun i => tri.all fun j => tri.all fun k => triple p i j k) ||
    !free tri f

theorem threeStates : (active.all fun a => active.all fun b =>
    active.all fun c => three #[a,b,c]) = true := by decide +kernel
#print axioms threeStates
end TwoLetters
