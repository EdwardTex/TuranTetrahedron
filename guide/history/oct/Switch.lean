import Std
namespace Switch

theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

-- Multiplication by xyz clears all three common-neighbour denominators.
set_option maxHeartbeats 1500000 in
theorem triple (x y z : Int) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    6*x*y*z ≤ x*x*(min (y+z) (3*y)) + y*y*(min (x+z) (3*x)) +
    z*z*(min (x+y) (3*x)) := by
  have hy : 0 ≤ y := by omega
  have hz : 0 ≤ z := by omega
  by_cases h : 2*x ≤ y
  · rw [Int.min_eq_right (by omega : 3*x ≤ x+z), Int.min_eq_right (by omega : 3*x ≤ x+y)]
    have ha : 0 ≤ min (y+z) (3*y) := Int.le_min.mpr ⟨by omega,by omega⟩
    have A := Int.mul_nonneg hx (sq (y-z))
    have B := Int.mul_nonneg (sq x) ha
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega
  rw [Int.min_eq_left (by omega : x+y ≤ 3*x)]
  by_cases j : 2*y ≤ z
  · rw [Int.min_eq_right (by omega : 3*y ≤ y+z), Int.min_eq_right (by omega : 3*x ≤ x+z)]
    have A := Int.mul_nonneg hx (sq (2*z-3*y))
    have B := Int.mul_nonneg hy (sq (2*z-3*x))
    have C := Int.mul_nonneg hx (sq y)
    have D := Int.mul_nonneg hy (sq x)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega
  rw [Int.min_eq_left (by omega : y+z ≤ 3*y)]
  by_cases k : 2*x ≤ z
  · rw [Int.min_eq_right (by omega : 3*x ≤ x+z)]
    have A := Int.mul_nonneg hx (sq (y-x-(z-2*x)))
    have B := Int.mul_nonneg hx (sq (y-x))
    have C := Int.mul_nonneg hy (sq (z-2*x))
    have D := Int.mul_nonneg (sq x) (show 0 ≤ 3*x-y by omega)
    have E := Int.mul_nonneg (sq x) (show 0 ≤ z-2*x by omega)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega
  rw [Int.min_eq_left (by omega : x+z ≤ 3*x)]
  have A := Int.mul_nonneg hx (sq (y-z))
  have B := Int.mul_nonneg hy (sq (x-z))
  have C := Int.mul_nonneg hz (sq (x-y))
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega
#print axioms triple
end Switch
