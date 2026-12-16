import Std

/-! Finite examples used by both versions of the repository home page.
    The SVG renderer imports the very same arrow and face functions. -/
namespace GeneralizedFDF.Pictures
abbrev Point := Fin 4
abbrev Arrows (α : Type) := α → α → Bool
abbrev Table (α : Type) := α → α → α → Bool

def source {α : Type} (a : Arrows α) (x y z : α) : Bool :=
  a x y && a x z

def isolated {α : Type} (a : Arrows α) (x y z : α) : Bool :=
  !(a x y || a y x || a x z || a z x)

/-- The complement of the Fon-der-Flaass covering rule. -/
def candidate {α : Type} (a : Arrows α) : Table α := fun x y z =>
  !(source a x y z || source a y z x || source a z x y ||
    isolated a x y z || isolated a y z x || isolated a z x y)

def noFour {α : Type} (h : Table α) (x y z t : α) : Bool :=
  !(h x y z && h y z t && h z t x && h t x y)

def labels : List (Point × Point × Point) :=
  [(0,1,2), (0,1,3), (1,2,3), (0,2,3)]

def mask (h : Table Point) : List Bool := labels.map fun (x,y,z) => h x y z

/-- A,B,C,D are 0,1,2,3. The ordinary example picks all triples containing B. -/
def ordinary : Table Point := fun x y z =>
  x != y && y != z && z != x && (x == 1 || y == 1 || z == 1)

def cycle (n : Nat) [NeZero n] : Arrows (Fin n) := fun x y => y == x + 1
def group (x : Point) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩
def original : Arrows Point := fun x y => cycle 3 (group x) (group y)
def square : Arrows Point := cycle 4

/-- Discard just the unordered triple ACD, preserving all repeated-position cases. -/
def repaired : Table Point := fun x y z =>
  candidate square x y z && !(x != y && y != z && z != x && x != 1 && y != 1 && z != 1)

def oriented (a : Arrows Point) : Prop :=
  ∀ x y, (a x y && a y x) = false
instance (a : Arrows Point) : Decidable (oriented a) := by unfold oriented; infer_instance

def inducedSquare (a : Arrows Point) (x y z t : Point) : Bool :=
  a x y && a y z && a z t && a t x && !(a x z || a z x || a y t || a t y)

def count (n : Nat) (h : Table (Fin n)) : Nat :=
  let xs := List.finRange n
  (xs.map fun x => (xs.map fun y => (xs.map fun z => (h x y z).toNat).sum).sum).sum

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem first :
    mask ordinary = [true,true,true,false] ∧
    ∀ x y z t, noFour ordinary x y z t = true := by decide +kernel

theorem second :
    oriented original ∧
    (∀ x y z t, inducedSquare original x y z t = false) ∧
    (∀ x y z, x ≠ y → y ≠ z → z ≠ x → candidate original x y z = ordinary x y z) ∧
    source original 2 0 3 = true ∧
    mask (candidate original) = [true,true,true,false] ∧
    (∀ x y z t, noFour (candidate original) x y z t = true) := by decide +kernel

theorem third :
    oriented square ∧ inducedSquare square 0 1 2 3 = true ∧
    mask (candidate square) = [true,true,true,true] ∧
    mask repaired = [true,true,true,false] ∧
    (∀ x y z, repaired x y z = true → candidate square x y z = true) ∧
    (∀ x y z, repaired x y z = repaired y x z ∧ repaired x y z = repaired y z x) ∧
    (∀ x y z t, noFour repaired x y z t = true) := by decide +kernel

theorem samples :
    count 3 (candidate (cycle 3)) = 15 ∧
    count 4 (candidate square) = 36 ∧ count 4 repaired = 30 := by decide +kernel

/-- The two rows in the worked example on the home page. -/
def byRepetition (repeatLabel : Bool) (h : Table Point) : Table Point := fun x y z =>
  ((x == y || y == z || z == x) == repeatLabel) && h x y z

theorem squareBreakdown :
    (∀ x y, candidate square x x y = square x y) ∧
    count 4 (byRepetition false (candidate square)) = 4*6 ∧
    count 4 (byRepetition false repaired) = 3*6 ∧
    count 4 (byRepetition true (candidate square)) = 4*3 ∧
    count 4 (byRepetition true repaired) = 4*3 ∧
    4*6+4*3 = 36 ∧ 3*6+4*3 = 30 ∧ 4^3 = 64 := by decide +kernel

theorem fractions : 15*9 = 5*27 ∧ 12*9 = 4*27 ∧ 30*9 < 5*64 := by decide
end GeneralizedFDF.Pictures
