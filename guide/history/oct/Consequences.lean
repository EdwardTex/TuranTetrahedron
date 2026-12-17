import Std
namespace Consequences
theorem eight (n p y b w : Int) (hn : n > 0) (hp : 9*p ≥ 5*n)
    (h : 3000000*p ≤ 1666122*n + 230000*(3*y-b-2*w)) :
    345000*(3*y-b-2*w) ≥ 817*n ∧ 3*y > b+2*w := by omega

theorem pair_count (n p b r v : Int) (hp : 9*p ≥ 5*n)
    (h : 3000000*p ≤ 1655424*n + 420000*(r+v-b)) :
    39375*(r+v-b) ≥ 1054*n := by omega
theorem near_count (n p b r : Int) (hp : 9*p ≥ 5*n)
    (h : 3000000*p ≤ 1664862*n + 310000*(r-b)) :
    465000*(r-b) ≥ 2707*n := by omega
theorem rational : 2 * 817 * 817 * 2500000 > (27 * 345000 * 345000 : Int) := by decide
theorem four (n f t u D : Int) (ht : t ≥ 0) (hu : u ≥ 0)
    (h : 4*D*D ≤ 21*f*(6*t+u)) (hf : 7*f ≤ 3*n) (hn : n ≥ 0) :
    2*D*D ≤ 27*n*(t+u) := by
  have A := Int.mul_le_mul_of_nonneg_right hf (by omega : 0 ≤ 6*t+u)
  have B := Int.mul_nonneg hn hu
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *
  simp only [←Int.mul_assoc] at *
  omega
#print axioms four
end Consequences
