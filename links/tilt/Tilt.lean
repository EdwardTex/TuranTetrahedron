import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Shoal
noncomputable section

-- A uniform n-point sample competes in the finite p+t*S objective.
theorem penalty (q p s top t e : ℝ)
    (h : q ≤ p) (ht : 0 < t)
    (compete : p+t*top-e ≤ q+t*s) :
    top-e/t ≤ s ∧ p-q ≤ t*(s-top)+e := by
  constructor
  · rw [sub_le_comm, le_div_iff₀ ht]
    linarith
  · linarith

-- Average a product over vertex signs, then average over the two signs
-- of the whole perturbation.
def signs (a b c : ℝ) :=
  ((1+a)*(1+b)*(1+c)+(1+a)*(1-b)*(1-c)+
    (1-a)*(1+b)*(1-c)+(1-a)*(1-b)*(1+c))/4
theorem spinMean (a b c : ℝ) : signs a b c = 1+a*b*c := by unfold signs; ring

def cond (a h k : ℝ) := ((1+a)*(h+k)^2+(1-a)*(h-k)^2)/2
theorem squareMean (a h k : ℝ) :
    (cond a h k + cond (-a) h k)/2 = h^2+k^2 := by unfold cond; ring
theorem lexMax (p s c v u w : ℝ) (hp : p+c ≤ p) (hn : p-c ≤ p)
    (sp : p+c = p → u ≤ s) (sn : p-c = p → w ≤ s)
    (id : (u+w)/2 = s+v) (hv : 0 ≤ v) : c = 0 ∧ v = 0 := by
  have h : c = 0 := by linarith
  exact ⟨h,by linarith only [hv,id,sp (by linarith),sn (by linarith)]⟩

-- T is the trilinear edge probability. In a null direction f, let
-- c = T(f,f,f) and b = T(f,f,root). Positive tilts in both directions
-- attain the same maximum, forcing the new root degree to be unchanged.
theorem nullSlice (p c b t : ℝ) (ht : 0 < t)
    (hl : p+t^3*c ≤ p) (hr : p-t^3*c ≤ p)
    (stationary : p+t^3*c = p → p+t^2*b = p) :
    c = 0 ∧ b = 0 := by
  have h : p+t^3*c = p := by linarith
  have h₁ : t^3*c = 0 := by linarith
  have h₂ : t^2*b = 0 := by linarith [stationary h]
  exact ⟨(mul_eq_zero.mp h₁).resolve_left (by positivity),
    (mul_eq_zero.mp h₂).resolve_left (by positivity)⟩

theorem polar (p x y z k : ℝ)
    (hf : x = 0) (hg : y = 0) (hs : x+2*z+y = 0)
    (expansion : k = p+z) : k = p := by linarith

-- A symmetric trilinear form evaluated on a convex cone generated
-- by the three vertices of a small triangle.
theorem cone (x y z a b c d e f g h i j : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 ≤ a*x^3+b*y^3+c*z^3 +
      3*(d*x^2*y+e*x^2*z+f*y^2*x+g*y^2*z+h*z^2*x+i*z^2*y)+6*j*x*y*z := by
  positivity

-- If the normalized slice count is k / m², check the integer gap
-- using the exact certificate in cove.
abbrev pass (m : Nat) :=
  219783668420166481*m^2 < 394408885067163152*(5*m^2/9+1)
theorem gaps : ((List.range 25).filter fun m => m > 0 && decide (pass m)) =
    [1,2,3,4,5,6,7,8,9,10,11,12,15,16,18,20,21,24] := by decide +kernel
theorem compare (m k : Nat) (ok : pass m)
    (bound : 394408885067163152*k ≤ 219783668420166481*m^2) :
    9*k ≤ 5*m^2 := by
  unfold pass at ok
  have aux : k < 5*m^2/9+1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt bound ok)
  omega
#print axioms penalty
#print axioms spinMean
#print axioms squareMean
#print axioms lexMax
#print axioms nullSlice
#print axioms polar
#print axioms cone
#print axioms gaps
#print axioms compare
end
end Shoal
