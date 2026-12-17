import Layer
namespace Gap
open Layer
set_option maxRecDepth 16000
set_option maxHeartbeats 450000000
abbrev PairT := T × T
abbrev Part := PairT × PairT × PairT
def pairs (l : List T) : List PairT :=
  l.flatMap fun i => (l.filter (fun j => i < j)).map (fun j => (i,j))
def removePair (l : List T) (p : PairT) : List T :=
  l.filter (fun i => i != p.1 && i != p.2)
def pts := List.finRange 6
def parts : List Part := (pairs pts).flatMap fun a =>
  let rem := removePair pts a
  (pairs rem).flatMap fun b => (pairs (removePair rem b)).map (fun d => (a,b,d))
def f1 (i j : T) (c : PairT) : Nat :=
  (face i j c.1).toNat + (face i j c.2).toNat
def f (a b c : PairT) : Nat :=
  f1 a.1 b.1 c + f1 a.1 b.2 c + f1 a.2 b.1 c + f1 a.2 b.2 c
def value (p q r : Part) : Nat := f p.1 q.2.1 r.2.1 + f p.2.1 q.2.2 r.2.2
def ok (p q r : Part) : Bool :=
  decide (6 ≤ value p q r + value q r p + value r p q)
-- In any violation, relabel cyclically until the first value is at most 1.
-- Its first F is then at most 1. Enumerate these branches only.
def check (a b c : PairT) : Bool :=
  if 2 ≤ f a b c then true
  else (parts.filter fun p => p.1 == a).all fun p =>
    (parts.filter fun q => q.2.1 == b).all fun q =>
    (parts.filter fun r => r.2.1 == c).all fun r => ok p q r
def exhaust : Bool :=
  (pairs pts).all fun a => (pairs pts).all fun b => (pairs pts).all fun c => check a b c
theorem count : parts.length = 90 := by decide +kernel
theorem gap : exhaust = true := by decide +kernel
#print axioms count
#print axioms gap
end Gap
