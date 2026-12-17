import Std

namespace Cycle

-- Each outsider forces two different unmarked holes.
theorem charge (missing marked extra : Int)
    (hm : marked + 2*extra ≤ missing) (he : 0 ≤ extra) :
    marked ≤ missing-extra := by omega

theorem inside (s d : Int) (bound : 2*s ≤ 12+d) (holes : 6 ≤ d) :
    s-d ≤ 3 := by omega

-- d scales the possibly fractional LP cost, u scales one unit.
theorem reserve (s raw d paid u : Int) (h : raw-d ≤ 3*u)
    (drop : s+paid ≤ raw) : s-(d-paid) ≤ 3*u := by omega

theorem inductionFour (m s rest : Int)
    (old : 4*rest ≤ 3*(m-4+1)) (h : s ≤ 3+rest) :
    4*s ≤ 3*(m+1) := by omega

theorem inductionNine (m s rest : Int) (hm : m≥5)
    (old : 4*rest ≤ 3*(m-2+1)) (h : s ≤ 4-(m-2)+rest) :
    4*s ≤ 3*(m+1) := by omega

theorem zeroGap (high low1 low2 : Int)
    (hs : 4 ≤ low1) (hc : 15 ≤ high+low2)
    (ht : high+low2+low1 ≤ 18) : False := by omega

theorem fiveCases (s l u k : Int) (h : 3*s+2*l ≤ 30) (hu : 2*u ≤ l)
    (hn : 0 ≤ k) (ha : 5*k ≤ 3*u) (he : u ≥ 3*k-k*(k-1)) :
    s ≤ 4 ∨ k=0 ∨ (k=1 ∧ u=3 ∧ 6≤l ∧ l≤7) := by
  by_cases t : k=1
  · subst k
    simp at he
    omega
  omega

theorem fiveLarge (r x y z a b c t : Int)
    (hr : r ≥ 3) (ha : a≥2) (hb : b≥2) (hc : c≥2) (hl : a+b+c ≤ 7)
    (hx : r+x ≤ 3+a ∧ (a=2 → r+x≤4))
    (hy : r+y ≤ 3+b ∧ (b=2 → r+y≤4))
    (hz : r+z ≤ 3+c ∧ (c=2 → r+z≤4)) (ht : t ≤ 3) :
    r+x+y+z+t-(a+b+c) ≤ 4 := by omega

theorem fiveEquality (a b c x y z p q r : Int)
    (s : 9 ≤ a+b+c+x+y+z+p+q+r)
    (h1 : a+b+p ≤ 3) (h2 : a+c+q ≤ 3) (h3 : b+c+r ≤ 3)
    (h4 : x+y+p ≤ 3) (h5 : x+z+q ≤ 3) (h6 : y+z+r ≤ 3)
    (h7 : p+q+r ≤ 3) (i : a+x ≤ 3) (j : b+y ≤ 3) (k : c+z ≤ 3) :
    a=1 ∧ b=1 ∧ c=1 ∧ x=1 ∧ y=1 ∧ z=1 ∧ p=1 ∧ q=1 ∧ r=1 := by
  have e : a=x ∧ b=y ∧ c=z := by omega
  omega

theorem sevenCases (s l u k : Int) (h : 5*s+4*l ≤ 105) (hu : 2*u ≤ l)
    (hn : 0 ≤ k) (ha : 7*k ≤ 3*u) (he : u ≥ 5*k-k*(k-1)) :
    s≤6 ∨ 8*k≤2*u := by
  by_cases g : l≥18
  · omega
  have t : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases t with t|t|t|t <;> subst k <;> simp at he <;> omega

theorem nineCases (s l u k : Int) (h : 7*s+6*l ≤ 252) (hu : 2*u ≤ l)
    (hn : 0 ≤ k) (ha : 9*k ≤ 3*u) (he : u ≥ 7*k-k*(k-1)) :
    s≤7 ∨ 8*k≤2*u ∨ (k=5 ∧ 15≤u ∧ u≤16) := by
  by_cases g : l≥33
  · omega
  have t : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases t with t|t|t|t|t|t <;> subst k <;> simp at he <;> omega

theorem star (u c : Int) (hu : u≤16) (hc : c≥15)
    (h : c+8*5 ≤ 3*u) : False := by omega

theorem toGoal (gap betasq cost : Int)
    (hcost : 3*betasq ≤ 2*cost) (hgap : 9*cost ≤ 10*gap) :
    27*betasq ≤ 20*gap := by omega

#print axioms charge
#print axioms inside
#print axioms reserve
#print axioms inductionFour
#print axioms inductionNine
#print axioms zeroGap
#print axioms fiveCases
#print axioms fiveLarge
#print axioms fiveEquality
#print axioms sevenCases
#print axioms nineCases
#print axioms star
#print axioms toGoal
end Cycle

namespace Cycle
theorem cyclicBlock (m s w : Int) (hm : m≥5) (hs : s≥3 ∧ s≤6)
    (hw : w≤20 ∧ w+s≤24 ∧ (s=3 ∨ w≤19)) :
    s+(m-4)*(w-20) ≤ 3 ∨ (m=5 ∧ s+(m-4)*(w-20)≤4) := by
  by_cases e : m=5
  · subst m
    simp
    omega
  by_cases e : s=3
  · have t := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m-4 by omega) (show w-20 ≤ 0 by omega)
    omega
  have t := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m-6 by omega) (show w-20 ≤ 0 by omega)
  simp only [Int.mul_sub, Int.sub_mul] at *
  omega
#print axioms cyclicBlock
end Cycle

namespace Cycle
theorem fifth (a b c s u v w : Int)
    (h : 2≤a ∧ a≤3) (hb : 2≤b ∧ b≤3) (hc : 2≤c ∧ c≤3)
    (l : a+b+c ≤ 7) (t : s ≤ 3)
    (x : 3+u≤3+a ∧ (a=2 → 3+u≤4))
    (y : 3+v≤3+b ∧ (b=2 → 3+v≤4))
    (z : 3+w≤3+c ∧ (c=2 → 3+w≤4)) : 3+u+v+w+s-(a+b+c)≤4 := by omega
-- The matching bound in units of 1/27.
theorem matching (p q r error : Int) (h : p ≤ 15*q-27*r+error) (e : error ≤ 27*r) :
    p ≤ 15*q := by omega
#print axioms matching
end Cycle
