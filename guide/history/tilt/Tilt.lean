import Std

namespace Tilt
private theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

-- Three colour masses u+x,u+y,u-x-y.  u is 1/3 of the total weight.
theorem deviation (x y u : Int) :
    (u+x)*(u+x)*(u+x)+(u+y)*(u+y)*(u+y)+(u-x-y)*(u-x-y)*(u-x-y)
     +u*(3*u)*(3*u)
     -2*u*((u+x)*(u+x)+(u+y)*(u+y)+(u-x-y)*(u-x-y)) - 3*u*u*u
    -- separate one remaining mass-square term in order to reuse the
    -- centred sum of squares in the probability identity
     -u*((u+x)*(u+x)+(u+y)*(u+y)+(u-x-y)*(u-x-y))
    = -3*x*y*(x+y) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

theorem product_bound (s t : Int) (h : 0 ≤ s+t) :
    4*s*t*(s+t) ≤ (s+t)*(s+t)*(s+t) := by
  have q := Int.mul_nonneg h (sq (s-t))
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

-- Laminar baseline over a unit square grid, using one comparison at
-- each cell. The two indicators here are given as the sole alternatives.
theorem cell (r s L x : Int) (h : x = 2*(L-r) ∨ x = 2*(L-s)) :
    2*(L-max r s) ≤ x := by omega

theorem rough (E F G P : Int) (h : F-E ≤ G) (hp : 3*G ≤ 8*P)
    (he : 0 ≤ E) : 3*F ≤ 8*(E+P) := by omega

theorem refined (X Y X' P : Int) (h : 3*X' ≤ 8*(X+P))
    (hy : 0 ≤ Y) : 3*(X'+Y) ≤ 8*(X+Y+P) := by omega

theorem settle (p a gain score loss charge diagonal err L prod nested : Int)
    (hp : p-a = 3*prod - 3*score - loss + gain)
    (ho : 4*prod ≤ L)
    (hf : 2*L ≤ 3*nested)
    (hr : 3*nested ≤ 8*(score+charge)+err)
    (hd : 3*charge + diagonal ≤ loss) :
    8*(p-a+diagonal) ≤ 8*gain+3*err := by omega

theorem parabola (A B C z d : Int)
    (ha : 0 < A) (hs : B*B ≤ A*C) :
    0 ≤ A*z*z + 2*B*z*d + C*d*d := by
  have t := sq (A*z+B*d)
  have v := Int.mul_le_mul_of_nonneg_right hs (sq d)
  apply Classical.byContradiction
  intro h
  have j := Int.mul_pos ha (show 0 < 0-(A*z*z + 2*B*z*d + C*d*d) by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc, Int.mul_zero, Int.zero_mul] at *
  simp only [←Int.mul_assoc] at *
  omega

#print axioms deviation
#print axioms product_bound
#print axioms cell
#print axioms rough
#print axioms refined
#print axioms settle
#print axioms parabola
end Tilt
