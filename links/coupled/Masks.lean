import Std

namespace Coupled
def masks := [0,1,2,3]
def bits := [0,1]
def one (m : Nat) := m == 1 || m == 2
def d (m : Nat) : Int := (m.testBit 1).toNat - (m.testBit 0).toNat

-- Three i's in time order and a common external j.
def safe (p q r : Nat) := bits.all fun a => bits.all fun b =>
  !(a != b && p.testBit a && q.testBit b && r != 0)
def legal (u v s t : Nat) :=
  d u == d v && d s == d t &&
  safe u u u && safe t t t && safe u v v && safe v u s &&
  safe s s u && safe t s s && safe s t v && safe v v t

-- Use an active first row as a base point. The squared distance
-- of the two states at j vanishes for both internal bits.
theorem base : (masks.all fun u => masks.all fun v => masks.all fun s =>
    masks.all fun t => !(legal u v s t && one u) ||
      (u == v && s == t && t != 3 && bits.all fun r =>
        (v.testBit r).toNat+(s.testBit r).toNat ==
        (u.testBit r).toNat+(t.testBit r).toNat)) = true := by decide +kernel

-- Zero mixed difference against an active base implies row constancy.
theorem propagate : (masks.all fun u => masks.all fun s => masks.all fun t =>
    !(bits.all fun r => (u.testBit r).toNat+(s.testBit r).toNat ==
       (u.testBit r).toNat+(t.testBit r).toNat) || s == t) = true := by decide +kernel

-- x = X(a,a), y = Y(a,.,c), z = Z(c,c). In ijii,
-- y accepting opposite bits twice and z accepting a bit is forbidden.
theorem cross : (masks.all fun x => masks.all fun y => masks.all fun z =>
    !(x != 3 && one z && d x == d y && safe y y z) || x == y) = true := by
  decide +kernel

-- A pair of selected earlier external vertices cannot be adjacent in
-- the link. Copy the late i, repeating its incident states.
theorem copy : (bits.all fun r => masks.all fun z => masks.all fun t =>
    bits.all fun e => !(e == 1 && z.testBit (1-r) && t.testBit (1-r)) ||
      bits.any fun b => z.testBit b && t.testBit b && e == 1) = true := by decide +kernel

-- Mixed pair of selected earlier vertices, in either relative order.
theorem mixed : (bits.all fun r => masks.all fun x => masks.all fun y =>
    masks.all fun z =>
    !(x != 3 && one z && z.testBit (1-r) && !x.testBit r &&
       d x == d y && safe y y z) || (!z.testBit r && !y.testBit r)) = true := by
  decide +kernel

-- Reusing the earlier j's state for two later i endpoints has no
-- effect on a row table. Two later i bits in iii remain independent.
theorem xorBit (r : Bool) : xor r r = false := by cases r <;> decide

#print axioms base
#print axioms propagate
#print axioms cross
#print axioms copy
#print axioms mixed
#print axioms xorBit
end Coupled
