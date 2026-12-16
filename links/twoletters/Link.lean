import Std
namespace LinkTest
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
def masks := [0,1,2,3]
def lo (a : Nat) := a.testBit 0
def hi (a : Nat) := a.testBit 1
def size (a : Nat) := (lo a).toNat + (hi a).toNat
def diff (a : Nat) : Int := (lo a).toNat - (hi a).toNat
def safe (cut : Bool) (a b c : Nat) : Bool :=
  if cut then !(lo a && hi b && c != 0)
  else !((lo a && hi b && lo c) || (hi a && lo b && hi c))

-- u,v on the diagonal. a,b in opposite directions.
def pair (cut : Bool) (u v a b : Nat) :=
  let s := safe cut
  s u u u && s v v v && diff u + diff v == diff a + diff b &&
  s u a a && s a u b && s b b u && s v b b && s b v a && s a a v

theorem heavy : ([true,false].all fun t => masks.all fun u => masks.all fun v =>
    masks.all fun a => masks.all fun b =>
    !pair t u v a b || (u != 3 && v != 3 &&
    (size a + size b ≤ 2 || (u == 0 && v == 0 && a == 3 && b == 3)))) = true := by
  decide +kernel

-- The heavy pair has both masks 3. Test every possible third state.
def third (t : Bool) (w a b c d : Nat) :=
  let s := safe t
  !(pair t 0 w a b && pair t 0 w c d &&
    s 3 a c && s 3 c a && s a 3 d && s c 3 b && s b d 3 && s d b 3) ||
    decide (size a + size b + size c + size d ≤ 4)

theorem neighbors : ([true,false].all fun t => masks.all fun w =>
    masks.all fun a => masks.all fun b => masks.all fun c =>
    masks.all fun d => third t w a b c d) = true := by decide +kernel
#print axioms heavy
#print axioms neighbors
end LinkTest
