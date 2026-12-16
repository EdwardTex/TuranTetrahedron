import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Batch
set_option grind.warning false -- Lean 4.19 emits a development notice for grind.
set_option maxHeartbeats 3000000
-- S labels the endpoints, E labels the chosen pairs.
def rewrite3 (x y z a b c h p q r : Bool) :=
  if a then (!z && p) else if b then (!x && q) else if c then (!y && r) else h

def inside (x y z a b c : Bool) :=
  (!a || (x && y)) && (!b || (y && z)) && (!c || (z && x))
def covered (a b c : Bool) : Int :=
  if a || b || c then 1 else 0
def ind (a : Bool) : Int := if a then 1 else 0
def every (p : Bool → Bool) := p false && p true
-- Each old internal face is lost at most once, even with three pivots.
theorem identity :
    (every fun x => every fun y => every fun z => every fun a => every fun b =>
     every fun c => every fun h => every fun p => every fun q => every fun r =>
      !(inside x y z a b c) ||
      (ind (rewrite3 x y z a b c h p q r) - ind h ==
       ind a * (ind (!z && p) - ind h) + ind b * (ind (!x && q) - ind h) +
       ind c * (ind (!y && r) - ind h) +
       ind h * (ind a + ind b + ind c - covered a b c))) = true := by
  decide +kernel

theorem safe (x y z w a b c d e f h i j k p q r s t u v l m n o g : Bool)
    (a1 : a = true → x = true ∧ y = true)
    (a2 : b = true → y = true ∧ z = true)
    (a3 : c = true → z = true ∧ x = true)
    (a4 : d = true → y = true ∧ w = true)
    (a5 : e = true → w = true ∧ x = true)
    (a6 : f = true → z = true ∧ w = true)
    (old : h = true → i = true → j = true → k = true → False)
    (ab : a = true → p = true → s = true → j = true → k = true → False)
    (bc : b = true → q = true → n = true → i = true → j = true → False)
    (ca : c = true → r = true → v = true → i = true → k = true → False)
    (bd : d = true → t = true → g = true → h = true → j = true → False)
    (da : e = true → u = true → m = true → h = true → k = true → False)
    (cd : f = true → l = true → o = true → h = true → i = true → False)
    (A : rewrite3 x y z a b c h p q r = true)
    (B : rewrite3 x y w a d e i s t u = true)
    (C : rewrite3 x z w c f e j v l m = true)
    (D : rewrite3 y z w b f d k n o g = true) : False := by
  unfold rewrite3 at *
  grind

theorem compatibleLinks (x y z a b c h p q r i j k : Bool)
    (a1 : a = true → x = true ∧ y = true)
    (a2 : b = true → y = true ∧ z = true)
    (a3 : c = true → z = true ∧ x = true)
    (old : h = true → i = true → j = true → k = true → False)
    (ab : a = true → p = true → j = true → k = true → False)
    (bc : b = true → q = true → i = true → k = true → False)
    (ca : c = true → r = true → i = true → j = true → False)
    (A : rewrite3 x y z a b c h p q r = true)
    (B : (i || a) = true) (C : (j || b) = true) (D : (k || c) = true) : False := by
  unfold rewrite3 at *
  grind

theorem deficit (p a D : ℝ) (low : 5/9 ≤ p) (high : p ≤ 2/3)
    (ha : 0 ≤ a) (cap : p + a ≤ 1)
    (test : p-D+3*(3*a/4)*(p+a) ≤ p*(1+3*a/4)^3) : a^2 ≤ D := by
  have H : p*(1+3*a/4)^3 - p - 3*(3*a/4)*p ≤
      2/3*(1+3*a/4)^3 - 2/3 - 3*(3*a/4)*(2/3) := by
    have w : 0 ≤ (1+3*a/4)^3-1-3*(3*a/4) := by
      linarith [sq_nonneg a, mul_nonneg (sq_nonneg a) ha]
    linarith only [mul_nonneg (sub_nonneg.mpr high) w]
  linarith only [H,test,mul_nonneg (sq_nonneg a) (show 0 ≤ 4/9-a by linarith)]

theorem price (a d b t : ℝ) (H : a^2+b ≤ 3*d) :
    t*a - d + b/3 ≤ 3/4*t^2 := by linarith [sq_nonneg (a-3*t/2)]
#print axioms identity
#print axioms safe
#print axioms compatibleLinks
#print axioms deficit
#print axioms price
end Batch
