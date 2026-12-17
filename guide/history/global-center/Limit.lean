import Std
namespace Limit
def t : Int := 6145060058718480382347043902
def N : Int := 55746004059780080426397469217620069
def D : Int := 10^35
def L (l h k : Int) :=
  N*(1000000000*(h-l)+35*t)-D*(557460049*h-1000000000*l+k*t)
def low := L 570484038252776203440 40660018278439127040000000000 5
def high := L 775201879800001781160 40471963275605581680000000000 20
theorem signs : low < 0 ∧ high < 0 ∧ 5*D < 35*N ∧ 35*N < 20*D ∧
    N * 34752152070967684480658640976193621 <
      D * 19372936104342592687223780710884803 := by decide
theorem no_shift (u v : Int) (hv : v > 0) :
    v*low + u*(35*N-5*D) < 0 ∨ v*high + u*(35*N-20*D) < 0 := by
  obtain ⟨a,b,c,d,_⟩ := signs
  by_cases e : u ≤ 0
  · left
    have h := Int.mul_lt_mul_of_pos_left a hv
    have k := Int.mul_le_mul_of_nonneg_right e (show 0 ≤ 35*N-5*D by omega)
    simp only [Int.mul_zero, Int.zero_mul] at h k
    omega
  · right
    have h := Int.mul_lt_mul_of_pos_left b hv
    have k := Int.mul_lt_mul_of_pos_left (show 35*N-20*D < 0 by omega) (show 0 < u by omega)
    simp only [Int.mul_zero] at h k
    omega
#print axioms no_shift
end Limit
