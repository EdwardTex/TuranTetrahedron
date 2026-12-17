import Std

/- Exact integer algebra after clearing denominators. No enumeration assumptions
   are discharged in this file. -/
namespace Affine

/-- Subtracting a common density converts a difference of two edge
indicators (possibly averaged) into two signed stationarity tests. -/
theorem recenter (f a b q : Int) :
    f * (a - b) = f * (a - q) - f * (b - q) := by
  simp only [Int.mul_sub]
  omega

/-- If endpoints u and v have slack l and h, a row evaluated at density
a/b has the sign of a*(h-l)*scale - b*(u*h-v*l). -/
theorem interpolate (u v a b l h scale : Int) :
    (v*b - a*scale)*l + (a*scale - u*b)*h =
    a*scale*(h-l) - b*(u*h-v*l) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  rw [Int.mul_left_comm v b l, Int.mul_left_comm u b h]
  omega

/-- Pointwise upper bound by the largest row root p/r. -/
theorem positive (a b p r num den : Int) (br : 0 < b) (rr : 0 < r)
    (dr : 0 < den) (root : num*r ≤ p*den) (above : p*b < a*r) :
    0 < a*den - b*num := by
  have i := Int.mul_le_mul_of_nonneg_left root (Int.le_of_lt br)
  have j := Int.mul_lt_mul_of_pos_right above dr
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm b p] at i
  rw [Int.mul_right_comm a r den] at j
  apply Classical.byContradiction
  intro bad
  have k := Int.mul_le_mul_of_nonneg_right (show a*den ≤ b*num by omega) (Int.le_of_lt rr)
  omega

def num : Nat := 6893117515135285654
def den : Nat := 12365204608995881889
theorem comparisons :
    5*den < 9*num ∧
    10^15*num < 557460853508274*den ∧
    10^9*num < 557460860*den ∧
    num * 540371501481299682 < 301237472486587007 * den ∧
    2801*den*540371501481299682 + 10^9*num*540371501481299682 <
    10^9*301237472486587007*den := by decide

/-- With the 71-point loss, the one-root bound covers beta <= 7/300. -/
theorem light :
    9*num*10^15*1000^3 + 5*21^3*den*10^15 <
    5*den*10^15*1000^3 + 9*1910462376553*den*1000^3 := by decide

#print axioms recenter
#print axioms interpolate
#print axioms positive
#print axioms comparisons
#print axioms light
end Affine
