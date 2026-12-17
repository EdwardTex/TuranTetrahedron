import Std
namespace Unequal
theorem square (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem offset (m b p g : Int) (hm : 18 ≤ m) (hg : g ≤ 6)
    (hcase : g ≤ 0 ∨ p ≤ 1 ∨ p = m-1) :
    let d := m-b-p
    2*(m-1)*g ≤ (2*m-1)*d*d + (b-p)*(b-p) := by
  dsimp
  have e := Int.mul_nonneg (show 0 ≤ 2*m-1 by omega) (square (m-b-p))
  have j := square (b-p)
  by_cases z : g ≤ 0
  · have t := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(m-1) by omega) z
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  have x := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 6-g by omega)
  let d := m-b-p
  have r := Int.mul_nonneg (show 0 ≤ m-18 by omega) (show 0 ≤ m-18 by omega)
  by_cases h : d ≤ -3 ∨ 3 ≤ d
  · have s : 0 ≤ d*d-9 := by
      rcases h with l|l
      · have t := Int.mul_nonneg_of_nonpos_of_nonpos (show d-3 ≤ 0 by omega) (show d+3 ≤ 0 by omega)
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
      · have t := Int.mul_nonneg (show 0 ≤ d-3 by omega) (show 0 ≤ d+3 by omega)
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
    have w := Int.mul_nonneg (show 0 ≤ 2*m-1 by omega) s
    dsimp [d] at w
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  by_cases hh : d ≤ -1 ∨ 1 ≤ d
  · have l : 0 ≤ d*d-1 := by
      rcases hh with l|l
      · have t := Int.mul_nonneg_of_nonpos_of_nonpos (show d-1 ≤ 0 by omega) (show d+1 ≤ 0 by omega)
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
      · have t := Int.mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ d+1 by omega)
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
    have w := Int.mul_nonneg (show 0 ≤ 2*m-1 by omega) l
    dsimp [d] at w
    by_cases l : 0 ≤ b-p
    · have t := Int.mul_nonneg (show 0 ≤ b-p-(m-4) by omega) (show 0 ≤ b-p+(m-4) by omega)
      simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
    have t := Int.mul_nonneg_of_nonpos_of_nonpos (show b-p-(m-4) ≤ 0 by omega) (show b-p+(m-4) ≤ 0 by omega)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  by_cases l : 0 ≤ b-p
  · have t := Int.mul_nonneg (show 0 ≤ b-p-(m-2) by omega) (show 0 ≤ b-p+(m-2) by omega)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  have t := Int.mul_nonneg_of_nonpos_of_nonpos (show b-p-(m-2) ≤ 0 by omega) (show b-p+(m-2) ≤ 0 by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem tangent (m s w : Int) :
    2*m*s*w - w*w ≤ m*m*s*s := by
  have t := square (m*s-w)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem soft (a b x : Int) :
    4*b*(a*x-b*x*x) ≤ a*a := by
  have t := square (a-2*b*x)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem endpoint (a b x t : Int) (ht : x ≤ t)
    (hb : 0 ≤ b) (ha : 2*b*t ≤ a) : a*x-b*x*x ≤ a*t-b*t*t := by
  have l := Int.mul_nonneg hb (show 0 ≤ t-x by omega)
  have k : 0 ≤ a-b*(x+t) := by
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  have r := Int.mul_nonneg k (show 0 ≤ t-x by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem excess (d missing extra rho betaSq : Int)
    (h : 27*betaSq ≤ 20*d+12*rho) (c : 5*extra ≤ 5*missing-3*rho) :
    27*betaSq ≤ 20*(d+missing-extra) := by omega

theorem net (d missing extra rho betaSq : Int)
    (h : 7*betaSq ≤ 4*(d+rho)) (c : 5*(extra-missing+rho) ≤ 2*betaSq) :
    27*betaSq ≤ 20*(d+missing-extra) := by omega
#print axioms offset
#print axioms tangent
#print axioms soft
#print axioms endpoint
#print axioms excess
#print axioms net
end Unequal
