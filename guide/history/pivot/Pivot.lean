import Std
namespace Pivot

theorem square (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Nonnegative denominator version of 1/(a+b) ≤ (1/a+1/b)/4. -/
theorem reciprocal (a b : Int) : 4*a*b ≤ (a+b)*(a+b) := by
  have h := square (a-b)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

/-- Tangent line for x/(a+b*x) at x=t after clearing denominators. -/
theorem jensen (a b x t : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x*(a+b*t)*(a+b*t) ≤ (a*x+b*t*t)*(a+b*x) := by
  have h := Int.mul_nonneg (Int.mul_nonneg ha hb) (square (x-t))
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  omega

theorem poly (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ 4752*u*u*u + 553*u*u*v - 330*u*v*v + 33*v*v*v := by
  have h := Int.mul_nonneg (square (8*u-v)) (show 0 ≤ 8*u+2*v by omega)
  have j := Int.mul_nonneg (square (10*u-v)) hv
  have k := Int.mul_nonneg (square u) hv
  have m := Int.mul_nonneg (square v) hv
  have n := Int.mul_nonneg (Int.mul_nonneg hu hv) hv
  have p := Int.mul_nonneg (square u) hu
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

theorem scalar (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (32*v-16*u)*33*(v+3*u)*(v+3*u) ≤
    (33*(v+3*u)-16*u)*(33*(v+3*u)-16*u)*v := by
  have h := poly u v hu hv
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

#print axioms reciprocal
#print axioms jensen
#print axioms scalar
end Pivot
