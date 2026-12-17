import Std
namespace Stars
/-- Floor capacities add up to at least n. Each of k floors loses strictly
less than one. The inequality is given after multiplying through by D. -/
theorem slots (n k D S : Int) (hD : 0 < D)
    (h : (n+k-1)*D < (S+k)*D) : n ≤ S := by
  apply Classical.byContradiction
  intro bad
  have q := Int.mul_le_mul_of_nonneg_right (show S+k ≤ n+k-1 by omega)
      (show 0 ≤ D by omega)
  omega

/-- Projection of an independent set among the copies, plus its root. -/
theorem projection (t own rest b : Int) (h : t+1 = own+rest)
    (h₁ : own ≤ b) (h₂ : rest ≤ b) : t+1 ≤ 2*b := by omega

theorem denomStep (k n : Int) :
    k*(2*n+k-1)-(k-1)*(2*n+k-2)=2*(n+k-1) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

/-- The tangent remainder after clearing all denominators.
Variables v and r are scaled with the same denominator m. -/
theorem tangent (a b v r m : Int) :
   a*(m-v)*(m-v)*(m-v)+3*b*v*v*m -
   (a*(m-r)*(m-r)*(m-r)+3*b*r*r*m+
      (6*b*r*m-3*a*(m-r)*(m-r))*(v-r)) =
    (v-r)*(v-r)*(a*(3*m-v-2*r)+3*b*m) := by
  simp only [Int.mul_sub, Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

theorem coeff (a b v r m : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hv : v ≤ m) (hr : r ≤ m) :
    0 ≤ a*(3*m-v-2*r)+3*b*m := by
  have s := Int.mul_nonneg ha (show 0 ≤ 3*m-v-2*r by omega)
  have t := Int.mul_nonneg (show 0 ≤ 3*b by omega) hm
  omega

theorem support68 :
   (301237472486587007:Int)*9*500000000000000 <
    (5*500000000000000+9*959016011183)*540371501481299682 := by decide

#print axioms slots
#print axioms projection
#print axioms denomStep
#print axioms tangent
#print axioms coeff
#print axioms support68
end Stars
