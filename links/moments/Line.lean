import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Line

-- On a line v(t)=o+t*u with |u|=1 and o perpendicular to u,
-- the two Gram inequalities give s*t ≤ s² and s*t ≤ t².
theorem atMostThree (a b c d : ℝ) (ab : a < b) (bc : b < c) (cd : c < d)
    (x : a*b ≤ b^2) (y : c*d ≤ c^2) : False := by
  have b0 : 0 ≤ b := by
    by_contra! h
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr ab) h]
  nlinarith [mul_pos (lt_of_le_of_lt b0 bc) (sub_pos.mpr cd)]

-- Test against the quadratic vanishing at the other two support points.
theorem separate (a b c x y z : ℝ) (ab : a ≠ b) (ac : a ≠ c)
    (mass : x+y+z = 0)
    (one : a*x+b*y+c*z = 0)
    (two : a^2*x+b^2*y+c^2*z = 0) : x = 0 := by
  have e : (a-b)*(a-c)*x = 0 := by
    calc
      _ = (a^2*x+b^2*y+c^2*z) - (b+c)*(a*x+b*y+c*z) + b*c*(x+y+z) := by ring
      _ = _ := by rw [mass, one, two]; ring
  exact (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac))
end Line
#print axioms Line.atMostThree
#print axioms Line.separate
