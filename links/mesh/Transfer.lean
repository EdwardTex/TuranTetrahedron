import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Mesh
set_option maxHeartbeats 1200000

-- g(t) = q - H((mu + t(y-mu))^3) = a*t+b*t^2+c*t^3.
-- The two assumptions test g(-1/R) and g(1/(2R)) after clearing cubes.
-- e = 1/n for a finite edge maximizer, or 0 for a simplex maximizer.
theorem interpolate (a b c R e : ℝ) (hr : 1 ≤ R)
    (back : -6*e*R^2 ≤ -a*R^2+b*R-c)
    (front : -24*e*R^2 ≤ 4*a*R^2+2*b*R+c) :
    3*R^2*(a+b+c) ≤ (6*R^3+3*R^2-3*R)*b + (48*R^4-30*R^2)*e := by
  have h : 1 ≤ R^2 := by nlinarith
  have l := mul_le_mul_of_nonneg_left back (show 0 ≤ 4*R^2-1 by linarith)
  have r := mul_le_mul_of_nonneg_left front (show 0 ≤ R^2-1 by linarith)
  linarith only [l,r]

-- Average the two opposite tilts. The linear terms in f cancel on each side.
theorem localBound (R e gap cost m u v b d : ℝ)
    (hr : 1 ≤ R) (he : 0 ≤ e) (hp : 0 ≤ cost)
    (lo : gap+3*m^3/4 ≤ (u+v)/2)
    (hi : b+d ≤ 6*cost)
    (a1 : 3*R^2*u ≤ (6*R^3+3*R^2-3*R)*b + (48*R^4-30*R^2)*e)
    (a2 : 3*R^2*v ≤ (6*R^3+3*R^2-3*R)*d + (48*R^4-30*R^2)*e) :
    gap+3*m^3/4 ≤ 9*R*cost + 16*R^2*e := by
  have hr0 : 0 < R := by linarith
  have hr2 := sq_pos_of_pos hr0
  have hr3 := mul_nonneg (sub_nonneg.mpr hr) hr2.le
  have hh : 0 ≤ 6*R^3+3*R^2-3*R := by nlinarith [sq_nonneg (R-1)]
  have hh' : 6*R^3+3*R^2-3*R ≤ 9*R^3 := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 6*R^2 by linarith)
  linarith only [a1,a2, mul_le_mul_of_nonneg_left hi hh,
    mul_le_mul_of_nonneg_right hh' hp, mul_nonneg hr2.le he,
    mul_le_mul_of_nonneg_left lo hr2.le]

-- Concentrating onto a subset: q - H(nu,nu,mu) and the discrepancy
-- of its mean vertex degree determine the quadratic cost exactly.
theorem cost (q h g : ℝ) : -(h-2*g+q)=(q-h)+2*(g-q) := by ring
end Mesh
#print axioms Mesh.interpolate
#print axioms Mesh.localBound
#print axioms Mesh.cost

namespace Mesh
-- Six packets with total signed mass zero, a,...,e are the partial sums.
theorem packets (a b c d e : ℝ) :
    a^2+(b-a)^2+(c-b)^2+(d-c)^2+(e-d)^2+e^2 ≤
      4*(a^2+b^2+c^2+d^2+e^2) := by
  linarith [sq_nonneg a, sq_nonneg e, sq_nonneg (a+b), sq_nonneg (b+c),
    sq_nonneg (c+d), sq_nonneg (d+e)]

theorem packetBound (B p W F y z : ℝ) (hp : 0<p)
    (hW : p*z ≤ B*W) (hF : p*F ≤ y) (h : y ≤ 4*z) :
    p^2*F ≤ 4*B*W := by
  linarith [mul_le_mul_of_nonneg_left hF hp.le, mul_le_mul_of_nonneg_left h hp.le]
end Mesh
#print axioms Mesh.packets
#print axioms Mesh.packetBound
