import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FlatBit
set_option maxHeartbeats 1200000

-- Coefficient along a null direction, plus an arbitrary multiple of it.
theorem nullCross (q d : ℝ) (h : ∀ t : ℝ, q + t*d ≤ 0) : d = 0 := by
  by_contra hd
  have g := h ((1-q)/d)
  rw [div_mul_cancel₀ _ hd] at g
  linarith

-- In units L=2Q-1, an active and an inactive state have mixed
-- difference at least -3 at the source and zero at the receiver.
theorem gap (K w r : ℝ) (hw : 0 < w) (hr : r ≤ 3)
    (test : ∀ t : ℝ, -K-2*w*t-w*r*t^2 ≤ 0) : w ≤ 3*K := by
  nlinarith [test (-(1/3))]

theorem gapUniversal (K w r : ℝ) (hw : 0 < w) (hr : r ≤ 1)
    (test : ∀ t : ℝ, -K-2*w*t-w*r*t^2 ≤ 0) : w ≤ K := by
  nlinarith [test (-1)]

-- Zero time cost at letter 1.
theorem still (h k : ℝ) (hk : k ≤ 0) (hh : h ≤ 0)
    (ps : 0 ≤ 2*(h+k)) : h = 0 ∧ k = 0 := by
  exact ⟨by linarith, by linarith⟩

-- Exclude a -2 defect on any ordering of 012.
theorem noDefect (x a b v s t : ℝ)
    (hx : b ≤ x) (hb : 0 < b) (ha : 0 < a) (ht : t ≤ 0)
    (hs : s = 0 ∨ s = -2) (hv : v ≤ x*s + b*t)
    (hn : a-b ≤ 2*v) : s = 0 := by
  rcases hs with hs | hs
  · exact hs
  · rw [hs] at hv
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le ht]

-- Two tags on the earlier side of the heavier receiver are necessary.
theorem split (a b u v : ℝ) (ha : 0 < a) (hab : a < b)
    (hl : -1 ≤ u) (hr : u ≤ 1) (he : a*u+b*v = 0) :
    v ≠ 1 ∧ v ≠ -1 := by
  constructor <;> intro h <;> rw [h] at he <;> nlinarith

-- Only the time of the 1 endpoint may be varied for free.
theorem propagate (a b c d e f : ℝ) (ha : a=b) (hc : c=d)
    (h1 : e=c) (h2 : f=b) (hd : d=0) (hf : f=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  exact ⟨by linarith, by linarith, by linarith, hd, by linarith, hf⟩

theorem zeroAll (b t : ℝ) (hb : 0 < b) (h : 0 = b*t) : t = 0 := by
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hb)

-- Cancel the positive weight in an adjacent swap with fixed 03 order.
theorem cycleValue (b f g : ℝ) (hb : 0 < b) (h : b*f = b*g) : f = g :=
  mul_left_cancel₀ (ne_of_gt hb) h

theorem paired (u v : ℝ) (h : u+v ≤ 1) : 2*u-1+(2*v-1) ≤ 0 := by linarith

-- Event of two independently sampled arcs from 2 to 3 forces a missing face.
theorem doubleArc (a b r s t : ℝ) (ha : 0 ≤ a)
    (hr : a ≤ b*r) (hs : a ≤ b*s) (h : t ≤ 1-2*r*s) :
    b^2*t ≤ b^2-2*a^2 := by
  have e := mul_le_mul hr hs ha (ha.trans hr)
  have g := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  linarith

-- Contradiction from the two centered degrees. No condition on 3 -> 0
-- beyond the old weight constraint is needed.
theorem twoDegrees (x y a b p f g u v : ℝ)
    (hb : 0 < b) (ha : 0 < a) (hbx : b ≤ x) (hx : x ≤ y+a)
    (mass : x+y+a+b = 1) (low : 1 ≤ 9*p)
    (one : p = 2*x*b*f) (two : p ≤ 2*x*b*g - a^2 + 2*a*b*u + v)
    (pair : f+g ≤ 0) (rep : u ≤ 1) (cost : v ≤ b^2-2*a^2) : False := by
  have h3 : 3*b ≤ 1 := by linarith
  have h4 : 9*b^2 ≤ 1 := by nlinarith
  have xp : 0 ≤ x*b := mul_nonneg (hb.le.trans hbx) hb.le
  have ap : 0 ≤ a*b := mul_nonneg ha.le hb.le
  have h5 := mul_nonpos_of_nonneg_of_nonpos xp pair
  have h6 := mul_le_mul_of_nonneg_left rep ap
  linarith [sq_nonneg (3*a-b)]

-- Equal weights are rescaled to one unit per letter.
theorem forceSide (F G f g : ℝ) (hF : F ≤ 2) (hG : 1 ≤ G)
    (gap : 1 ≤ F-G) (hf : f ≤ 1) (hg : g ≤ 1) (sum : f+g = F) :
    F = 2 ∧ G = 1 ∧ f = 1 ∧ g = 1 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- For two unit changes on the same root, the corrected mixed difference
-- has odd parity. A positive sign would give a null direction whose
-- cross term with a time change at that root is nonzero.
theorem sign (m n : ℤ) (r : m = 2*n+1 ∨ m = 2*n-1)
    (lo : -1 ≤ m) (hi : m ≤ 1) (np : m ≠ 1) : m = -1 := by omega

theorem bothPositiveImpossible (q w : ℝ) (hw : 0 < w)
    (test : ∀ t : ℝ, q + t*(4*w) ≤ 0) : False := by
  linarith [nullCross _ _ test]

theorem stationarySum (p q : ℝ) (u v : ℤ)
    (st : (u:ℝ) + v - p - q = 0) :
    p+q = ((u+v:ℤ):ℝ) := by
  rw [Int.cast_add]; linarith

theorem integerRoot (p a g : ℝ) (u v r s : ℤ)
    (ha : a = (u:ℝ)) (hg : g = (v:ℝ))
    (slot : 16*p = (r:ℝ)+(s:ℝ)*(a+g)) :
    16*p = ((r+s*(u+v):ℤ):ℝ) := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_add, slot, ha, hg]

theorem noInteger (p : ℝ) (n : ℤ) (low : 1 ≤ 9*p) (cap : 8*p < 1)
    (slot : 16*p = (n:ℝ)) : False := by
  have h : (1:ℝ) < n := by linarith
  have g : (n:ℝ) < 2 := by linarith
  have hn : 1 < n := by exact_mod_cast h
  have gn : n < 2 := by exact_mod_cast g
  omega

theorem singlePartial (K w A B : ℝ) (g : w ≤ 3*K)
    (k : K ≤ A-B) (bb : w ≤ B) : 4*w ≤ 3*A := by linarith
#print axioms nullCross
#print axioms gap
#print axioms gapUniversal
#print axioms still
#print axioms noDefect
#print axioms split
#print axioms propagate
#print axioms zeroAll
#print axioms cycleValue
#print axioms paired
#print axioms doubleArc
#print axioms twoDegrees
#print axioms forceSide
#print axioms sign
#print axioms bothPositiveImpossible
#print axioms stationarySum
#print axioms integerRoot
#print axioms noInteger
#print axioms singlePartial
end FlatBit
