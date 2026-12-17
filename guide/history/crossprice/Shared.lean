import Four
namespace Shared
open Ordered
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000

-- d is an endpoint of the ratio degree(1)/degree(2).
-- u is an endpoint of 1 minus normalized overlap, independently per matching.
def score (d u i j k : Nat) (ik jk h : Bool) : Nat :=
  let c0 := c i j k true ik jk h
  let top := k > max i j
  let full := ik && jk
  let extra := if full && !h && k == 1 && max i j == 2 && min i j == 0 then 1-d else 0
  let cost := if !h && (decide top || (!ik && !jk)) then
      (if full && k == 2 then 1-d else 1)*2*u
      else if !h && (ik != jk) then u else 0
  c0 + extra - cost

-- Add two to the signed margin before taking the minimum, so it fits in Nat.
def pay (d i j k l : Nat) (ij kl ik il jk jl p q r s : Bool) : Nat :=
  if !(ij && kl) then 2 else
  let margin := fun u =>
    score d u i j k ik jk p + score d u i j l il jl q +
    score d u k l i ik il r + score d u k l j jk jl s + 2*u
  min (margin 0) (margin 1)
def shared (ij ik il jk jl p q : Bool) : Nat :=
  b (ij && ik && il && jk && jl && !p && !q)
def test (z : Nat) (a c d e f g p q r s : Bool) : Bool :=
  let x := pay z 0 1 2 3 a g c d e f p q r s
  let y := pay z 0 2 1 3 c f a d e g p r q s
  let w := pay z 0 3 1 2 d e a c f g q r p s
  let demand := z * shared a c d e f p q + shared c a d e g p r +
    shared d a c f g q r + shared e a f c g p s +
    shared f a e d g q s + shared g c e d f r s
  decide (6 + demand ≤ x+y+w)
theorem zero : ∀ a c d e f g p q r s : Bool, (p && q && r && s) = false →
    test 0 a c d e f g p q r s = true := by decide +kernel
theorem one : ∀ a c d e f g p q r s : Bool, (p && q && r && s) = false →
    test 1 a c d e f g p q r s = true := by decide +kernel
#print axioms zero
#print axioms one
end Shared
