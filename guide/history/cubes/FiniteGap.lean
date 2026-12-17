import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace FiniteGap
set_option maxHeartbeats 1000000

theorem robust {ha hb va vb da db ka kb kx ε t : ℝ}
    (p : 0 ≤ ha) (pt : t ≤ 1) (_v : 0 ≤ va) (w : 0 ≤ vb)
    (d : 0 ≤ da) (e : 0 ≤ db) (a : 0 ≤ ka) (_b : 0 ≤ kb) (x : 0 ≤ kx) (y : 0 ≤ ε)
    (st : 2*(ha+hb) = 3*(va+vb+2*(da+db)+2*(ka+kb+kx))-2*(ka+kb+kx)+ε)
    (side : vb+4*db+2*da+2*kb+2*kx ≤ 2*ha)
    (lt : va+vb+2*(da+db)+2*(ka+kb+kx)+ε < 2/7) :
    4*(hb+db+ka+2*kb)+va+2*t*ha < 2-4*kx := by
  linarith [mul_nonneg (sub_nonneg.mpr pt) p]

theorem clean {ha hb va vb da db ea eb t W : ℝ}
    (_ht : t ≤ 1) (_v : 0 ≤ va) (w : 0 ≤ vb)
    (d : 0 ≤ da) (_e : 0 ≤ db) (a : 0 ≤ ea) (b : 0 ≤ eb)
    (sta : 2*hb=2*vb+va+4*da+2*db+ea)
    (stb : 2*ha=2*va+vb+4*db+2*da+eb)
    (val : W=va+vb+2*(da+db)+ea+eb)
    (_lt : W < 11/30) :
    ha ≤ W ∧ 4*(hb+db)+va+2*t*ha ≤ 4*W-va+2*t*ha := by
  constructor <;> linarith

theorem massLower {t W ha v m : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (h : ha ≤ W)
    (lt : W < 11/30)
    (pivot : 2+2*t^2 ≤ 4*W-v+2*t*ha+t^2*m) :
    9/5 < m := by
  by_contra! he
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg t),
    mul_le_mul_of_nonneg_left (show ha ≤ 11/30 by linarith) ht,
    sq_nonneg (1-t),show t^2 ≤ t by nlinarith]

theorem massUpper {a n m h t : ℝ}
    (hh : 1/2 ≤ h) (ht : t ≤ 1) (hm : 9/5 < m) (hn : m ≤ n)
    (cross : a*n ≤ a+(1+t)*n-t*m-h) : a < 2 := by
  by_contra! he
  linarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ n-1 by linarith),
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hn)]

theorem strong {ha W t va : ℝ} (p : 0 ≤ ha) (h : ha ≤ W) (lt : W < 11/30)
    (cs : ha^2 ≤ 2*va) (low : ha ≤ 2*(1-t)) :
    4*W-va+2*t*ha < 2 := by
  linarith [mul_le_mul_of_nonneg_left low p,
    mul_nonneg (show 0 ≤ 11/30-ha by linarith) (show 0 ≤ 2-3/2*(11/30+ha) by linarith)]

theorem count {r u v : ℝ} (hu : v ≤ u) (h : 0 ≤ r)
    (cap : u ≤ r*v) (pair : u*v ≤ r*(u+v)) :
    u+v ≤ (r+1)^2 := by
  rcases le_total v (r+1) with l|l
  · nlinarith
  · have z : v ≤ 2*r := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ v-r by linarith)]
    have s : v ≤ r^2+r := by
      have hh : 1 ≤ r := by linarith
      nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < v-r by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr s)]

theorem algebra (l h x y : ℝ) (hs : x+y=l-h) :
    (l-h/3)*(x+h/3)*(y+h/3) + h/3*((l-h/3)^2+(x+h/3)^2+(y+h/3)^2)
      = (l-h)*x*y + h*(l-1)*(l+1-h) + h*(1-h)+8*h^3/27 := by
  rw [show x=l-h-y by linarith]
  ring
#print axioms robust
#print axioms clean
#print axioms massLower
#print axioms massUpper
#print axioms strong
#print axioms count
#print axioms algebra
end FiniteGap
