import Std
namespace Light

/-- A tangent check on a rational interval uses just two endpoint tests. -/
theorem linearBound (m v a b : Int) (hm : 0 ≤ v) (hv : v ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ a+b*m) : 0 ≤ a+b*v := by
  rcases Int.le_total b 0 with h|h
  · have t := Int.mul_nonneg_of_nonpos_of_nonpos h (show v-m ≤ 0 by omega)
    rw [Int.mul_sub] at t
    omega
  · have t := Int.mul_nonneg h hm
    omega

/-- After clearing denominators, the difference F(u)-F(h) equals a
nonnegative linear term plus the convex tangent remainder. -/
theorem delta (a b u h m : Int) :
    a*(m-u)*(m-u)*(m-u)+3*b*u*u*m -
    (a*(m-h)*(m-h)*(m-h)+3*b*h*h*m) =
    (h-u)*(3*a*(m-h)*(m-h)-6*b*h*m)
    +(h-u)*(h-u)*(a*(3*m-u-2*h)+3*b*m) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm,
   Int.mul_left_comm, Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega

theorem decrease (a b u h m : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hh : u ≤ h) (hm : h ≤ m)
    (slope : 6*b*h*m ≤ 3*a*(m-h)*(m-h)) :
    a*(m-h)*(m-h)*(m-h)+3*b*h*h*m ≤ a*(m-u)*(m-u)*(m-u)+3*b*u*u*m := by
  have t : 0 ≤ h-u := by omega
  have v := Int.mul_nonneg ha (show 0 ≤ 3*m-u-2*h by omega)
  have w := Int.mul_nonneg (show 0 ≤ 3*b by omega) (show 0 ≤ m by omega)
  have f := Int.mul_nonneg t (show 0 ≤ 3*a*(m-h)*(m-h)-6*b*h*m by omega)
  have g := Int.mul_nonneg (Int.mul_nonneg t t)
      (show 0 ≤ a*(3*m-u-2*h)+3*b*m by omega)
  have eq := delta a b u h m
  omega

theorem split (j a b s t : Nat) (hs : s < a) (ht : t < b)
    (eq : j=s+t+1) : j < a+b := by omega

theorem support71 :
   (301237472486587007:Int)*9*1000000000000000 <
    (5*1000000000000000+9*1910462376553)*540371501481299682 := by decide

#print axioms linearBound
#print axioms delta
#print axioms decrease
#print axioms split
#print axioms support71
end Light
