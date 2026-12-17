import Std
namespace Ordered

-- Block contributions after choosing a high block earlier in the order.
theorem charges (n s : Int)
    (p : (n=2 ∧ s≤2) ∨ (n=3 ∧ s≤3) ∨ (n=4 ∧ s≤3)) :
    3*(s-1) ≤ 2*n ∧ 3*(s-2) ≤ n ∧ s≤3 := by omega

theorem manyEights (k : Int) (h : 3 ≤ k) :
    3*k-k*(k-1) ≤ 3 := by
  have e := Int.mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ k-3 by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_one, Int.one_mul] at *
  omega

theorem firstEight (m k s : Int) (hm : 7 ≤ m)
    (h : (k=1 ∧ 3*(s-3) ≤ 2*(m-2)) ∨
      (k=2 ∧ 3*(s-4) ≤ m-4) ∨ (k≥3 ∧ s≤3)) :
    4*s ≤ 3*(m+1) ∨ m=8 := by omega

theorem otherBlocks (a b s n : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 4*s ≤ 3*n+3*a+2*b-2*a*(a-1)-2*b*(b-1)-4*a*b) :
    4*s ≤ 3*(n+1) := by
  by_cases h0 : a+b ≤ 1
  · have j : a=0 ∨ a=1 := by omega
    have k : b=0 ∨ b=1 := by omega
    rcases j with l|l <;> rcases k with r|r <;> subst a <;> subst b <;> omega
  have t := Int.mul_nonneg (show 0 ≤ a+b-2 by omega) (show 0 ≤ 2*(a+b)-1 by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

theorem nine (m s rest : Int) (hm : m≥7) (prev : 4*rest ≤ 3*(m-2)+10)
    (h : s≤4-(m-2)+rest) : 4*s ≤ 3*(m+1) := by omega

-- m is the sample size. a/b is a rational endpoint for F.
def boundary (m s a b : Int) : Prop :=
  12*s*b*b+(m-2)*m*(m-1)*a*a ≤ 6*m*(m-1)*a*b
instance (m s a b : Int) : Decidable (boundary m s a b) := by unfold boundary; infer_instance
theorem intervals :
  boundary 3 3 4 3 ∧ boundary 3 3 4 1 ∧
  boundary 5 4 3 5 ∧ boundary 5 4 4 3 ∧
  boundary 7 6 1 2 ∧ boundary 7 6 3 5 ∧
  boundary 9 7 1 3 ∧ boundary 9 7 1 2 := by decide

theorem small (t : Int) (h : t≥9) :
    9*(t+1)*(t+2) ≤ 18*(t-1)*(t-1) := by
  have k := Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t-7 by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

theorem transfer (f g b d unit : Int) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hb : 0 ≤ b) (h : f ≤ g+27*b) (hu : 0 < unit)
    (hl : 9*f ≤ 2*unit) (h2 : g*g ≤ 12*unit*d) :
    f*f ≤ 12*unit*(d+b) := by
  have i := Int.mul_nonneg hb (show 0 ≤ 2*unit-9*f by omega)
  have j := Int.mul_nonneg hb (show 0 ≤ 12*unit by omega)
  by_cases z : f ≤ g
  · have t := Int.mul_nonneg (show 0 ≤ g-f by omega) (show 0 ≤ g+f by omega)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
      Int.mul_left_comm,Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega
  have t := Int.mul_nonneg (show 0 ≤ g+27*b-f by omega) (show 0 ≤ f+g by omega)
  have u := Int.mul_nonneg hb (show 0 ≤ f-g by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega
#print axioms firstEight
#print axioms otherBlocks
#print axioms small
#print axioms intervals
#print axioms transfer
end Ordered

namespace Ordered

-- u is the number of inconsistent triples, a the anchor's error count.
theorem five (s l u a : Int)
    (h : 3*s+2*l ≤ 30) (hl : 2*u ≤ l) (hu : 0 ≤ u)
    (ha : 5*a ≤ 3*u) (he : u ≥ 3*a-a*(a-1))
    (noerr : a≤0 → s≤4) (one : a=1 → l=6 → s≤5) : s ≤ 5 := by
  by_cases e : a≤0
  · exact Int.le_trans (noerr e) (by decide)
  by_cases g : l≥7
  · omega
  have k : a=1 := by omega
  subst a
  simp at he
  omega

theorem seven (s l u a : Int)
    (h : 5*s+4*l ≤ 105) (hl : 2*u ≤ l) (hu : 0 ≤ u)
    (ha : 7*a ≤ 3*u) (he : u ≥ 5*a-a*(a-1))
    (noerr : a≤0 → s≤6) (one : a=1 → s≤6)
    (two : a=2 → l≥16 → s≤6) : s ≤ 6 := by
  by_cases e : a≤0
  · exact noerr e
  by_cases g : l≥18
  · omega
  have k : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases k with k|k|k
  · exact one k
  · subst a
    simp at he
    exact two rfl (by omega)
  · subst a
    simp at he
    omega

def goalEndpoint (m s a b : Int) : Prop :=
  40*s*b*b+3*(m-2)*m*(m-1)*a*a ≤ 20*m*(m-1)*a*b
instance (m s a b : Int) : Decidable (goalEndpoint m s a b) := by
  unfold goalEndpoint; infer_instance
theorem allIntervals :
  goalEndpoint 3 3 4 3 ∧ goalEndpoint 3 3 4 1 ∧
  goalEndpoint 5 5 4 5 ∧ goalEndpoint 5 5 4 3 ∧
  goalEndpoint 7 6 9 20 ∧ goalEndpoint 7 6 4 5 ∧
  goalEndpoint 11 9 1 3 ∧ goalEndpoint 11 9 9 20 := by decide

#print axioms five
#print axioms seven
#print axioms allIntervals
end Ordered

namespace Ordered
-- The root deletion formulae after multiplying through by the positive denominators.
theorem obstruction (n : Int) (hn : 10000000 ≤ n) :
    0 < n-5 ∧ n-5 ≤ 9*(n-1) ∧
    0 < 9*n*n-12*n-5 ∧
    (9*n*n-12*n-5) ≤ 13*(n-1)*(n-1) := by
  have h := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-100 by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega
#print axioms obstruction
end Ordered
