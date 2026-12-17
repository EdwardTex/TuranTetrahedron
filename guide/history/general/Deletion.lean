import Std
namespace DeleteBound

/-- The integer step, valid for every positive integer k. -/
theorem consecutive (d k : Int) : 0 ≤ (d-k)*(d-k+1) := by
  by_cases h : k ≤ d
  · exact Int.mul_nonneg (by omega) (by omega)
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem charge (d k : Int) :
    (2*k-d)*(d+1) ≤ k*(k+1) := by
  have h := consecutive d k
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,Int.mul_one,Int.one_mul,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  simp only [← Int.mul_assoc] at *
  omega

theorem six (d : Int) : (6-d)*(d+1) ≤ 12 := by
  have h := charge d 3
  rw [show (2:Int)*3=6 by decide, show (3:Int)*(3+1)=12 by decide] at h
  omega

theorem weighted (a p d : Int) :
     (6*a+p)*(6*a+p)-4*(p+d)*(6*a-d) =
     (6*a-p-2*d)*(6*a-p-2*d) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.mul_comm, Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

/-- An old edge with two possible roots must lose at least one realization. -/
theorem witness : ∀ a b c d : Bool,
    (a && b && c && d) = false → a = true → b = true → c = false ∨ d = false :=
  by decide

#print axioms charge
#print axioms six
#print axioms weighted
#print axioms witness
end DeleteBound
