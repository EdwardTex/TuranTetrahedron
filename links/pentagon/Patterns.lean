import Std
namespace LoopTest
def lo (a : Nat) := a.testBit 0
def hi (a : Nat) := a.testBit 1
def delta (a : Nat) : Int := (hi a).toNat - (lo a).toNat
def masks := [0,1,2,3]
def single (a : Nat) := a == 1 || a == 2
def ok (a b c : Nat) :=
  !((lo a && hi b && lo c) || (hi a && lo b && hi c))

-- r,s,t are the internal colors. A loop cannot allow both colors.
def T (kind r s t : Nat) : Bool :=
  match kind with
  | 0 => r == t && r != s
  | 1 => r == 0 && s == 1
  | _ => r != s

def bits := [0,1]
theorem loop : ([0,1,2].all fun k => masks.all fun u =>
    !(bits.all fun r => bits.all fun s => bits.all fun t =>
      !(T k r s t && u.testBit r && u.testBit s && u.testBit t)) ||
    u != 3) = true := by decide +kernel

-- u,v are diagonal, a,b off diagonal. Constant diagonal derivative.
def pair (u v a b : Nat) :=
  delta u == delta v && delta a + delta b == delta u + delta v &&
  ok u u u && ok v v v && ok u a a && ok a u b && ok b b u &&
  ok v b b && ok b v a && ok a a v

theorem pins : (masks.all fun u => masks.all fun v =>
    masks.all fun a => masks.all fun b =>
    !pair u v a b || ((u == 0 && v == 0) ||
      (single u && u == v && a == u && b == u))) = true := by decide +kernel

-- Having fixed the last internal color u, there is always a cyclic
-- triangle using two freely chosen colors in the other slots.
theorem middle : (bits.all fun u => bits.any fun r =>
    bits.any fun s => T 0 r s u) = true := by decide +kernel

-- Repeating each of the two i vertices' cross states on two j copies.
theorem opposite (A B : Bool) (h : (A && A && B && B) = false) :
    ¬ (A = true ∧ B = true) := by
  cases A <;> cases B <;> simp_all

-- All graphs occur in the link of the final vertex of a forward XOR.
theorem xorLink (edge : Bool) : T 2 edge.toNat 0 0 = edge := by
  cases edge <;> decide
theorem cutLink (edge : Bool) : T 1 (!edge).toNat 1 1 = edge := by
  cases edge <;> decide
#print axioms loop
#print axioms pins
#print axioms middle
#print axioms opposite
#print axioms xorLink
#print axioms cutLink
end LoopTest
