import Std
namespace Packing
-- All probabilities and their products have the same common denominator u.
theorem nineMean (h v c s₂ s₃ u : Int)
    (h9 : 27*h + 3*v + 18*c ≤ 54*u-81*s₂+27*s₃)
    (hr : v+6*c ≥ 13*u-27*s₂+9*s₃) : 9*h ≤ 5*u := by omega

theorem deficiency (h c s₂ s₃ d u : Int)
    (h9 : 27*h + 3*u + 18*c ≤ 54*u-81*s₂+27*s₃)
    (hd : c=2*u-3*s₂-d) :
    9*h ≤ 5*u-9*s₂+9*s₃+6*d := by omega

theorem tangent (p t u : Int) (h : p+2*t ≤ u) :
    t*t*(u-t)+(2*t*u-3*t*t)*(p-t) ≤ p*p*(u-p) := by
  have b : 0 ≤ (p-t)*(p-t) := by
    rcases Int.le_total 0 (p-t) with z|z
    · exact Int.mul_nonneg z z
    · exact Int.mul_nonneg_of_nonpos_of_nonpos z z
  have e := Int.mul_nonneg b (show 0 ≤ u-p-2*t by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

theorem residual (a q l t b : Int) (hq : a < q) (ha : 0 < a)
    (hl : l < a) (ht : 0 < t)
    (hp : t*(q-a+l) ≤ b*q) : t*l < b*a := by
  have i := Int.mul_pos (show 0 < a-l by omega) (show 0 < q-a by omega)
  have j := Int.mul_pos ht i
  have k := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ a by omega)
  apply Classical.byContradiction
  intro h
  have m := Int.mul_le_mul_of_nonneg_left (show b*a ≤ t*l by omega) (show 0 ≤ q by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega
#print axioms nineMean
#print axioms deficiency
#print axioms tangent
#print axioms residual
end Packing
