import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Clone
noncomputable section
def R (p u h r : ℝ) := p*(3*(u-r)^2 - (u-r)^3) + 6*u*r*h
def Gain (m c s f : ℝ) := 3*c*(2*(m-c)*s-f)
theorem balance (p u h r m c s f : ℝ)
  (H : p*(1-3*u+3*r)-6*u*r*h + Gain (m+r) c s f ≤ p*(1-u+r)^3) :
  Gain (m+r) c s f ≤ R p u h r := by
  unfold R
  linarith only [H]
theorem optimal (m c s f : ℝ) :
  3*(2*m*s-f)^2 - 8*s*Gain m c s f = 3*(2*m*s-f-4*c*s)^2 := by
  unfold Gain; ring
theorem cut (m s f D : ℝ) (hs : 0 < s) (hf : 0 ≤ f) (ht : f ≤ 2*m*s)
  (budget : ∀ c : ℝ, 0 ≤ c → c ≤ m → Gain m c s f ≤ D) :
  3*(2*m*s-f)^2 ≤ 8*s*D := by
  let c := (2*m*s-f)/(4*s)
  have eq : 4*c*s = 2*m*s-f := by
    change 4*((2*m*s-f)/(4*s))*s = _
    rw [show 4*((2*m*s-f)/(4*s))*s = ((2*m*s-f)/(4*s))*(4*s) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr ht) (by positivity)
  have hc' : c ≤ m := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [eq,ht,hf]
  have g := mul_le_mul_of_nonneg_left (budget c hc hc') (show 0 ≤ 8*s by positivity)
  have e : 3*(2*m*s-f)^2 - 8*s*Gain m c s f = 0 := by
    rw [optimal,eq];ring
  linarith only [g,e]
theorem cubic (p u m t r : ℝ) (hp : 0 < p)
  (hr : 3*p*r = 2*m*t)
  (budget : Gain m (m/3) (r*t) (r^2*p) ≤ p*(3*u^2-u^3)) :
  4*m^3*t^2 ≤ 9*p^2*(3*u^2-u^3) := by
  have sq : (3*p*r-2*m*t)^2 = 0 := by rw [hr];ring
  have e : 4*m^3*t^2 = 9*p*Gain m (m/3) (r*t) (r^2*p) := by
    unfold Gain
    linarith only [congrArg (fun z : ℝ => m*z) sq]
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_left budget hp.le]
end
end Clone
#print axioms Clone.balance
#print axioms Clone.optimal
#print axioms Clone.cut
#print axioms Clone.cubic
