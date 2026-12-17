import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Hinge
set_option maxHeartbeats 1400000

-- X sends u of its f units to the first receiver with mark +.
-- Of the h units at the second receiver, v have mark -.
theorem paired (x y f h u v g G p : ℝ)
    (pos : 2*p-x = 2*u-f+h-2*v) (overlap : p ≤ u+g-y)
    (sub : v ≤ h) (bal : 2*g ≤ G) :
    x+2*y-f-h+2*(h-v) ≤ 2*g ∧ x+2*y-f-h ≤ G := by
  constructor <;> linarith

theorem gap (x y f h G : ℝ) (first : f ≤ y)
    (he : x+2*y-f-h ≤ G) :
    f+h-G ≤ 2*h-x := by linarith

theorem rigidity (a b f h y G : ℝ) (ha : a ≤ b) (hb : b ≤ 1)
    (hf : f ≤ y) (hh : h ≤ a) (cost : 1 ≤ f+h-G)
    (bound : 1+2*y-f-h ≤ G) :
    a = 1 ∧ b = 1 ∧ f = y ∧ h = 1 ∧ G = y := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

-- The mixed difference m has odd parity. A Gram bound and a test fix its sign.
theorem onlyMinus (m n : ℤ) (odd : m = 2*n+1 ∨ m = 2*n-1)
    (gram : m^2 ≤ 3) (test : (0:ℤ) ≤ -2*m) : m = -1 := by
  have h : -1 ≤ m ∧ m ≤ 1 := by
    constructor
    · by_contra! e
      have : m ≤ -2 := by omega
      nlinarith
    · by_contra! e
      have : 2 ≤ m := by omega
      nlinarith
  omega

theorem mixedTest (m : ℝ)
    (q : ∀ s t : ℝ, -1-2*(s+t)-s^2-3*t^2+2*m*s*t ≤ 0) :
    m ≤ -1 := by
  nlinarith [q (-1) (-(1+m)/3)]

def evenSmall (z : ℝ) := z = -2 ∨ z = 0 ∨ z = 2
def oddSmall (z : ℝ) := z = -3 ∨ z = -1 ∨ z = 1

theorem bothPartial (y k l : ℝ) (lo : 1 ≤ y) (hi : y ≤ 2)
    (hk : evenSmall k) (hl : evenSmall l) (st : k*y-y+l = 0) :
    y = 2 := by
  rcases hk with h|h|h <;> rw [h] at st <;>
    rcases hl with j|j|j <;> linarith

-- If y=2 and the other weights are one, the earliest 0 slot
-- has integral numerator, whereas the density forces it into (2,3).
theorem forbidden (p : ℝ) (n : ℤ) (lo : 1 ≤ 9*p) (hi : 25*p < 3)
    (slot : 25*p = (n:ℝ)) : False := by
  have q : (2:ℝ) < n := by linarith
  have r : (n:ℝ) < 3 := by linarith
  have : 2 < n := by exact_mod_cast q
  have : n < 3 := by exact_mod_cast r
  omega

-- A three-element subset of a binary product realizes all three
-- nonzero patterns of coordinate differences.
theorem threeCorners (a b c : Bool × Bool) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p q : Bool) (hn : p = true ∨ q = true) :
    ((xor a.1 b.1, xor a.2 b.2) = (p,q)) ∨
    ((xor a.1 c.1, xor a.2 c.2) = (p,q)) ∨
    ((xor b.1 c.1, xor b.2 c.2) = (p,q)) := by
  rcases a with ⟨a,b₁⟩; rcases b with ⟨c₁,d⟩; rcases c with ⟨e,f⟩
  revert a b₁ c₁ d e f p q
  decide

theorem checker (a b c d : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (h : a+b=2) (g : c+d=2) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 := by omega

-- Diagonal, row and column checks for the two-label target.
theorem transpose (p q h k : ℝ) (hpq : p+q = 1)
    (cancel : p*h-q*k = p*k-q*h) : h = k := by
  linarith [congrArg (fun z => z*(h-k)) hpq]

theorem parity (d e f z : ℤ) (h : d=1) (j : e=1) (k : f=1)
    (prod : d+e-f=2*z) : False := by omega

-- The stationarity equation with a third point before the pair.
theorem before (a b t g u v : ℝ) (ab : a ≤ b) (bx : b ≤ 1)
    (tl : 1 ≤ 3*t) (tu : t ≤ 2*a-1) (gu : g ≤ a)
    (gl : 1+t-a ≤ g) (hu : oddSmall u) (hv : evenSmall v)
    (stat : g-2*t = u*a+v*b) (split : u = -3 → g = a) :
    b = 1 ∧ g = a ∧ t = 2*a-1 := by
  have lower : -a ≤ g-2*t := by linarith
  have upper : g-2*t < a := by linarith
  rcases hu with h|h|h
  · have e := split h
    rw [h] at stat
    rcases hv with j|j|j <;> rw [j] at stat <;>
      exact ⟨by linarith, e, by linarith⟩
  · rw [h] at stat
    rcases hv with j|j|j <;> rw [j] at stat <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · rw [h] at stat
    rcases hv with j|j|j <;> rw [j] at stat <;>
      exact ⟨by linarith, by linarith, by linarith⟩

-- Cost at the 1 root of a missing active middle face.
theorem missing (y g t M R N : ℝ) (hy : 0 < y) (ht : 0 ≤ t)
    (ord : t ≤ g) (mass : y = g+t)
    (hm : y*M = t-2*g) (hr : y^2*R = 2*g*t-t^2) (hn : N=0) :
    2*M-R-N ≤ -1 := by
  have m : 2*M ≤ -1 := by
    apply le_of_mul_le_mul_left _ hy
    linarith
  have r : 0 ≤ R := by
    apply le_of_mul_le_mul_left _ (by nlinarith : 0 < y^2)
    nlinarith
  linarith

-- Weight relation from the third point after the pair.
theorem after (a y u v k : ℝ) (ha : a ≤ 1) (hl : 2 ≤ 3*a)
    (hy : y = 3*a-1) (hu : oddSmall u) (hv : v = -1 ∨ v = 1)
    (hk : evenSmall k) (stat : 1+u*y+v*a+k = 0)
    (neg : u = -3 → y ≤ a) :
    a = 1 ∧ y = 2 := by
  have h : u ≠ -3 := fun e => by linarith [neg e]
  rcases hu with h1|h1|h1
  · contradiction
  all_goals
    rw [h1] at stat
    rcases hv with h2|h2 <;> rw [h2] at stat <;>
      rcases hk with h3|h3|h3 <;> exact ⟨by linarith, by linarith⟩

theorem residual (y a b F G : ℝ) (ab : a ≤ b) (bu : b ≤ 1)
    (fy : F ≤ a+b) (gy : y ≤ G) (hp : y ≤ 3*(F-G))
    (gap : F-G ≤ 2*a-y)
    (large : 1 ≤ y → y ≤ F-G) :
    y ≤ 3*a/2 ∧ (y < 1 ∨ (a=1 ∧ b=1 ∧ y=1)) := by
  constructor
  · linarith
  rcases lt_or_ge y 1 with h|h
  · exact Or.inl h
  have e := large h
  exact Or.inr ⟨by linarith, by linarith, by linarith⟩
-- The local three-state counterexample. An internal XOR reads two
-- binary bits from its earliest point. Mixed states use
-- the directed cycle modulo 3.
def turn (a b : ℕ) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

def edge (i j k : Bool) (a b c : ℕ) : Prop :=
  match i, j, k with
  | true, true, true | false, false, false => a ≤ 1 ∧ b ≤ 1 ∧ a ≠ b
  | true, true, false => turn b c
  | true, false, false => a = 0 ∧ c = 1
  | _, _, _ => False

theorem localExample (i j k l : Bool) (a b c d e f : ℕ)
    (abc : edge i j k a b d) (abd : edge i j l a c e)
    (acd : edge i k l b c f) (bcd : edge j k l d e f) : False := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [edge,turn] at * <;> first | contradiction | omega

#print axioms paired
#print axioms gap
#print axioms rigidity
#print axioms onlyMinus
#print axioms mixedTest
#print axioms bothPartial
#print axioms forbidden
#print axioms threeCorners
#print axioms checker
#print axioms transpose
#print axioms parity
#print axioms before
#print axioms missing
#print axioms after
#print axioms residual
#print axioms localExample
end Hinge
