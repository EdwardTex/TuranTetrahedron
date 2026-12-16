import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace JointFlow

-- Sum of the deletion bounds. There are u-2 surviving copies of each
-- request and u-3 surviving copies of each paid face.
theorem discount (u g c s : ℤ) (h : (u-2)*g - (u-3)*c ≤ s) :
    c ≤ s + (u-2)*(c-g) := by linarith
theorem strictCut (u g c : ℤ) (h : (u-2)*g - (u-3)*c ≤ 0)
    (hc : 0 < c) (hg : g ≤ c) : g < c := by
  by_contra bad
  have eq : g = c := by linarith
  rw [eq] at h
  linarith

theorem expansion (P p u d h a r g c : ℝ) :
    P*(1+(r-1)*u)^3 -
      (p + 3*(r-1)*d + 3*(r-1)^2*h + (r-1)^3*a + 3*r^2*g - r^3*c) =
    (P-p) + 3*(r-1)*(P*u-d) + 3*(r-1)^2*(P*u^2-h) +
      (r-1)^3*(P*u^3-a) - r^2*(3*g-r*c) := by ring

theorem estimate (g c q e t : ℝ) (ht : t ≤ 1/2)
    (he : 0 ≤ e) (hq : 0 ≤ q)
    (h : (1-t)^2*(3*g-(1-t)*c) ≤ e+3*t^2*q) :
    3*g ≤ (1-t)*c + 4*e + 12*t^2*q := by
  have hh : 1/4 ≤ (1-t)^2 := by nlinarith [sq_nonneg (1/2-t)]
  by_cases hn : 0 ≤ 3*g-(1-t)*c
  · linarith [mul_nonneg (sub_nonneg.mpr hh) hn]
  · linarith [mul_nonneg (sq_nonneg t) hq]

theorem gap (g c q e t : ℝ) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (eq : t*(2*c+24*q) = c)
    (h : 3*g ≤ (1-t)*c + 4*e + 12*t^2*q) :
    c^2 ≤ (4*c+48*q)*(c-3*g+4*e) := by
  have aux : t*c ≤ 2*(c-3*g+4*e) := by
    linarith [congrArg (fun x : ℝ => t*x) eq, mul_nonneg (sq_nonneg t) hc]
  linarith [mul_le_mul_of_nonneg_left aux (show 0 ≤ 2*c+24*q by linarith),
    congrArg (fun x : ℝ => c*x) eq]

#print axioms discount
#print axioms strictCut
#print axioms expansion
#print axioms estimate
#print axioms gap

-- Bernstein averaging at t = 3/m, with x = 1/m.
def avg (x a b c : ℝ) := (1-3*x)^2*a + 2*(3*x)*(1-3*x)*b + (3*x)^2*c
theorem coefficients (x : ℝ) :
    avg x 18 15 12 = 18*(1-x) ∧
    avg x 18 9 4 = 18*(1-x)*(1-2*x) ∧
    avg x 0 18 36 = 108*x ∧
    avg x 0 18 24 = 108*x*(1-x) := by
  unfold avg
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

-- Each row multiplies by the corresponding falling-factorial sample
-- moment after clearing the denominators, omitting common counts.
theorem factors (x : ℝ) :
    let L := 18*(1-x)
    let J := 18*(1-x)*(1-2*x)
    (2*36*27:ℝ) = 1944 ∧
    2*3*L*18 = 1944*(1-x) ∧
    3/2*2*L*18 = 972*(1-x) ∧
    3/2*6*J*6 = 972*(1-x)*(1-2*x) ∧
    2*108*x*9 = 1944*x ∧
    3/2*108*x*(1-x)*6 = 972*x*(1-x) ∧
    3*L*18 = 972*(1-x) := by
  dsimp
  repeat' first | constructor | ring
#print axioms coefficients
#print axioms factors
end JointFlow
