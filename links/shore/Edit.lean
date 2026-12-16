import Std
set_option grind.warning false
namespace Shore

-- The first endpoint precedes the second one in the chosen order.
def edit (s t j d r : Bool) := if s then d else if t then r else j

-- J is the starting link. D is any orientation with independent out-neighbourhoods.
-- For sorted y,z,w the three pairs are yz, yw, zw.
theorem ordered (a b c j k l d r e u f v : Bool)
    (old : (j && k && l) = false)
    (y : (d && e) = false) (z : (r && f) = false) (w : (u && v) = false) :
    (edit a b j d r && edit a c k e u && edit b c l f v) = false := by
  cases a <;> cases b <;> cases c <;> simp_all [edit, Bool.and_eq_false_iff]

def bit (a : Bool) : Int := if a then 1 else 0
theorem account (s t j d r : Bool) :
    bit (edit s t j d r) - bit j =
      bit s * (bit d - bit j) + bit t * (bit r - bit j) +
      bit s * bit t * (bit j - bit r) := by
  cases s <;> cases t <;> cases j <;> cases d <;> cases r <;> decide

-- On any subset of S_x, replace the rows of L_x with the same independent set O_x.
def reset (s t j o p : Bool) := if s then p else if t then o else j
theorem noNewTriangle (a b c j k l x y z : Bool)
    (ax : (a && x) = false) (by' : (b && y) = false) (cz : (c && z) = false)
    (ij : (x && y && j) = false) (ik : (x && z && k) = false)
    (il : (y && z && l) = false) (old : (j && k && l) = false) :
    (reset a b j x y && reset a c k x z && reset b c l y z) = false := by
  cases a <;> cases b <;> cases c <;> simp_all [reset, Bool.and_eq_false_iff] <;> grind

theorem resetCost (s t j o p : Bool)
    (so : (s && o) = false) (tp : (t && p) = false) :
    bit (reset s t j o p) - bit j =
      bit s * (bit p - bit j) + bit t * (bit o - bit j) + bit s * bit t * bit j := by
  cases s <;> cases t <;> cases j <;> cases o <;> cases p <;> first | decide | contradiction

-- Directed equality from x is s, directed equality into x is e.
theorem mixed (sy ey sz ez oz : Bool) (ss : (sy && sz) = false)
    (ee : (ey && ez) = false) (row : sy = true → oz = true)
    (back : (ez && oz) = false) (cross : (ey && sz) = false) :
    ((sy || ey) && (sz || ez)) = false := by
  cases sy <;> cases ey <;> cases sz <;> cases ez <;> cases oz <;> simp_all

-- On a real face, a strict pair suffices to permit a neutral deletion.
theorem strictDrop (alpha d size : Nat) (containsEndpoint : Bool)
    (h : size + containsEndpoint.toNat = alpha) (opt : size ≤ d)
    (strict : d < alpha) : containsEndpoint = true ∧ size = d ∧ d + 1 = alpha := by
  cases containsEndpoint <;> simp_all <;> omega

#print axioms ordered
#print axioms account
#print axioms noNewTriangle
#print axioms resetCost
#print axioms mixed
#print axioms strictDrop
end Shore

namespace Shore
def cnt (p : Bool) : Int := if p then 1 else 0
-- D-edges oriented along the cyclic order and against it; B-edges are blank.
theorem charge (d e f r s t a b c h : Bool)
    (dis : (a && (d || r) || b && (e || s) || c && (f || t)) = false)
    (orient : (d && r || e && s || f && t) = false)
    (miss : (h && (d && t || e && r || f && s || a && b || b && c || c && a)) = false) :
    cnt h + cnt (d && t) + cnt (e && r) + cnt (f && s) +
    cnt (a && b) + cnt (b && c) + cnt (c && a) - 2 * cnt (a && b && c) ≤ 1 := by
  revert d e f r s t a b c h
  decide +kernel
#print axioms charge
end Shore

namespace Shore
-- On the ordered triple i,j,k, record both arrows leaving i.
def full (ij ik h : Bool) : Prop := (ij = true → h = !ik) ∧ (ik = true → h = !ij)

-- x,y blank; z in O_x and not O_y; w in O_y and not O_x.
theorem incomparable (xy yx xz yz xw yw xyz xyw xzw yzw : Bool)
    (blank : (xy || yx) = false)
    (left : (xz && !yz) = true) (right : (yw && !xw) = true)
    (free : (xyz && xyw && xzw && yzw) = false)
    (a : full xy xz xyz) (b : full yx yw xyw)
    (c : full xz xw xzw) (d : full yz yw yzw) : False := by
  unfold full at *
  grind

theorem disjoint (xy yx xz yz h : Bool) (arc : xy = true) (back : yx = false)
    (a : full xy xz h) (b : full yx yz h) : (xz && yz) = false := by
  unfold full at *
  grind

theorem fourClasses (a b c d e f : Bool) :
    (a && b || a && c || b && c || !a && d || !a && e || d && e ||
     !b && !d || !b && f || !d && f || !c && !e || !c && !f || !e && !f) = true := by
  revert a b c d e f
  decide +kernel

#print axioms fourClasses
-- A triple of classes with no transitive triangle must be cyclic.
theorem cyclic (x y z : Bool)
    (src : (x && !z || y && !x || z && !y) = false) :
    x = y ∧ y = z := by
  cases x <;> cases y <;> cases z <;> simp_all
#print axioms incomparable
#print axioms disjoint
#print axioms cyclic
end Shore
