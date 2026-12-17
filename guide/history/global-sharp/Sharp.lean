import Std
namespace Sharp
def bit (a : Bool) : Nat := if a then 1 else 0

/-- Edges a=01,b=02,c=03,d=12,e=13,f=23, labels increasing in D-degree.
Each summand uses one central edge. -/
def paths (a b c d e f : Nat) : Nat :=
    a*(b*e*(1-d)+c*d*(1-e))
  + b*(a*f*(1-d)+c*d*(1-f))
  + c*(a*f*(1-e)+b*e*(1-f))
  + d*(a*f+e*b*(1-f))
  + e*(a*f+d*c*(1-f))
  + f*(b*e+d*c)

def matchings (a b c d e f : Nat) := a*f+b*e+c*d

/-- The missing triple has sorted edges 01,02,12 named a,b,c.
The opposite point connects to its vertices by u,v,w respectively. -/
def pay (a b c u v w : Nat) : Nat :=
  c*u*(2-a-b)+b*v*(1+(1-a)*(1-c))+a*w*(1+(1-b)*(1-c))

def check (a b c d e f : Nat) : Bool :=
  let p := paths a b c d e f
  let m := 2*matchings a b c d e f
  decide (m ≤ p+pay a b d c e f ∧ m ≤ p+pay a c e b d f ∧
          m ≤ p+pay b c f a d e ∧ m ≤ p+pay d e f a b c)

set_option maxHeartbeats 4000000
theorem localBound : ∀ a b c d e f : Bool,
  check (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) = true := by decide +kernel

theorem missingBudget : ∀ a b c : Bool, pay (bit a) (bit b) (bit c) 1 1 1 =
  if a || b || c then 2 else 0 := by decide +kernel

/-- The center/leaf degree identity once all terms share a denominator. -/
theorem sumBound (B T M X Y Z : Int)
    (hy : Y ≤ B-X-T) (hz : Z ≤ M) : X+Y+Z ≤ B-T+M := by omega

macro "normInt" : tactic => `(tactic| (
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  try simp only [←Int.mul_assoc]
  omega))
theorem square (u t z : Int) :
  u*u+2*t*u-2*z*u+(z-t)*(z-t)=(u+t-z)*(u+t-z) := by normInt

theorem square_tail (u t z : Int) (hu : 0 ≤ u) (ht : z ≤ t) :
  2*z*u ≤ u*u+2*t*u := by
  have h := Int.mul_nonneg (show 0 ≤ t-z by omega) hu
  have h' := Int.mul_nonneg hu hu
  normInt

theorem group (u t : Int) : t*t*t-3*t*u*u+2*u*u*u=(u-t)*(u-t)*(2*u+t) :=
  by normInt
theorem limit (n : Int) :
  (4*n+5)*(4*n+5)-16*n*(n+1)=24*n+25 := by normInt

/-- At beta=19/100 we have d=229/900. -/
def g : Nat := 3*229*2000+27*19^2*9-5*200000
theorem largeBeta : 0 < g ∧ g^2*900^3 < 4*229^3*1800000^2 := by decide

/-- t=17/108, w=17/125, ell=5*125^2/(9*108^2). -/
def num : Nat := 5*125^2
def den : Nat := 9*108^2
def lhs : Nat := 3*108*den - (4*108-2*17)*num
theorem atom : 0 < lhs ∧ lhs^2*den < 4*108^2*(den-num)^3 := by decide

#print axioms localBound
#print axioms missingBudget
#print axioms square
#print axioms group
#print axioms limit
#print axioms largeBeta
#print axioms atom
end Sharp
