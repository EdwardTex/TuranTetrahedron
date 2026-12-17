import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Extremal
-- Product likelihood under three fair vertex signs.
noncomputable def spin (a b c : ℝ) :=
  ((1+a)*(1+b)*(1+c)+(1+a)*(1-b)*(1-c)+
    (1-a)*(1+b)*(1-c)+(1-a)*(1-b)*(1+c))/4
theorem mean (a b c : ℝ) : spin a b c = 1+a*b*c := by unfold spin; ring

-- After integration in the third vertex and its two seeds.
noncomputable def cond (a h k : ℝ) := ((1+a)*(h+k)^2+(1-a)*(h-k)^2)/2
theorem price (a h k : ℝ) :
    (cond a h k + cond (-a) h k)/2 = h^2+k^2 := by unfold cond; ring
theorem tie {p s c v u w : ℝ} (hp : p+c ≤ p) (hn : p-c ≤ p)
    (sp : p+c = p → u ≤ s) (sn : p-c = p → w ≤ s)
    (id : (u+w)/2 = s+v) (hv : 0 ≤ v) : c = 0 ∧ v = 0 := by
  have h : c = 0 := by linarith
  exact ⟨h,by linarith only [hv,id,sp (by linarith),sn (by linarith)]⟩

-- Variation along a vector annihilated by the degree kernel.
theorem cubic {p c t : ℝ} (ht : 0 < t)
    (hl : p+t^3*c ≤ p) (hr : p-t^3*c ≤ p) : c = 0 := by
  have : t^3*c = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left (by positivity)

-- Quadratic coefficient in the sum of the two squared codegree objectives.
theorem second (h k x y t : ℝ) :
    ((h+t*k)^2*(1+t*x)*(1+t*y)+(h-t*k)^2*(1-t*x)*(1-t*y))/2 =
      h^2 + t^2*(k^2+2*h*k*(x+y)+h^2*x*y) + t^4*k^2*x*y := by ring

-- A finite interpolation identity for a tetrahedron with four distinct groups.
theorem window : (9:ℝ)/16 - 5/9 = 1/144 := by norm_num
end Extremal
