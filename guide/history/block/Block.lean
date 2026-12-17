import Std
namespace Blocks
/-- One row contributes three loop indicators and three cyclic pairs.
The loops and the starts of ordinary pairs are disjoint. -/
theorem row (loops edges : Nat) (h : loops + edges ≤ 3) (g : edges ≤ 2) :
    loops + 2*edges ≤ 5 ∧ (loops + 2*edges = 5 → loops = 1 ∧ edges = 2) := by
  omega

theorem twoSquare (x y : Int) :
    x*x+y*y-2*x*y=(x-y)*(x-y) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega

theorem cubic (x y z : Int) :
   2*(x*x*x+y*y*y+z*z*z-3*x*y*z)=
   (x+y+z)*((x-y)*(x-y)+(y-z)*(y-z)+(z-x)*(z-x)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

/-- Actual signs of the three exceptional equalities, after clearing denominators. -/
theorem case2 (x y z : Int) :
   2*y*y*x+2*z*z*x-4*x*y*z=2*x*((y-z)*(y-z)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

theorem case3 (x y z : Int) :
    x*x*y+x*x*z+y*y*x+y*y*z+z*z*x+z*z*y-6*x*y*z =
    x*((y-z)*(y-z))+y*((x-z)*(x-z))+z*((x-y)*(x-y)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

theorem case4 (x y z : Int) :
    2*x*x*z+2*y*y*x+2*y*y*z+2*z*z*x-8*x*y*z =
    2*x*((y-z)*(y-z))+2*z*((x-y)*(x-y)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega

/-- A local inequality pays an integer gain from an ordered set of
deficits. The list of payments may contain negative gains. -/
def paid : List (Int × Int) → Int
 | [] => 0
 | (cost,gain)::t => cost - gain + paid t

theorem sumPaid (l : List (Int × Int)) (h : ∀ q ∈ l, q.2 ≤ q.1) : 0 ≤ paid l := by
  induction l with
  | nil => simp [paid]
  | cons a l ih =>
    have ge := h a (by simp)
    have b := ih (fun q hq => h q (by simp [hq]))
    cases a; simp only [paid] at *
    omega

theorem count (a b c t : Int) :
    15*(a*a*a + b*b*b + c*c*c) +
    3*15*(a*a*b+a*a*c+b*b*a+b*b*c+c*c*a+c*c*b) +
    6*(15+t)*a*b*c = 15*(a+b+c)*(a+b+c)*(a+b+c)+6*t*a*b*c := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega
#print axioms row
#print axioms twoSquare
#print axioms cubic
#print axioms case2
#print axioms case3
#print axioms case4
#print axioms sumPaid
#print axioms count
end Blocks
