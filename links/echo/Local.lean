import Std
namespace Echo

-- a,b are the two decisions of the earlier copies on each side.
-- first is true if the first i precedes the first j.
theorem rectangle (a b first : Bool) :
    !(a && (first || !b) && b && (!first || !a)) = true := by
  cases a <;> cases b <;> cases first <;> decide

theorem onePair (xy xz h : Bool) (ind : xy = true → xz = true → h = false)
    (p q : Bool) : !((xy && p) && (xz && q) && h) = true := by
  cases xy <;> cases xz <;> cases h <;> simp_all

-- Row contributions in eight times the correction. The two bits are low/high.
def row (l h : Bool) : Nat := 6*l.toNat+18*h.toNat
def bill (a b c d : Bool) : Nat :=
  2*(a && c).toNat+3*((a && d).toNat+(b && c).toNat)+8*(b && d).toNat

theorem static (a b : Bool) :
    row a a + row b b + 16*(a && b).toNat =
       24*(a.toNat+b.toNat) + bill a a b b := by
  cases a <;> cases b <;> decide

-- Star on five vertices. All undominated static rows select either the centre
-- or all other leaves. The centre selects one leaf.
def star (k t : Nat) : Nat :=
  let V := List.range 4
  let q := (V.filter k.testBit).length
  let m := 4-q
  3 + 3*q + 9*m - (2 * (k.testBit t).toNat + (m*(m-1)))
theorem starMax :
    ((List.range 16).all fun k => (List.range 4).all fun t =>
      star k t ≤ 27) = true ∧ star 0 0 = 27 := by decide +kernel

-- Two permanent leaves, including the centre's choice, and two switching leaves.
theorem starSplit :
    row true true + 6 * row true true + 6 * row false true + 2 * row true false =
    220 + bill true true true true + 4*bill true true false true +
      bill false true false true := by decide +kernel

-- The charge for a missing pair in a link cannot include opposite arrows.
theorem localCharge (a b h : Bool) (simple : (a && b) = false)
    (left : a = true → h = false) (right : b = true → h = false) :
    a.toNat + b.toNat + h.toNat ≤ 1 := by
  cases a <;> cases b <;> cases h <;> simp_all

#print axioms rectangle
#print axioms onePair
#print axioms static
#print axioms starMax
#print axioms starSplit
#print axioms localCharge
end Echo
