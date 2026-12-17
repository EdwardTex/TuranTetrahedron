import Std
namespace Comp
/-- Clearing denominators at the common choice s = 9 beta / 10. -/
theorem atChoice (b s : Int) (hs : 10*s=9*b) :
    20*(9*s*b-5*s*s) = 81*b*b := by
  have t := congrArg (fun x : Int => x*s) hs
  have u := congrArg (fun x : Int => x*b) hs
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

/-- 4-3 ell <= 4m + 69*68*m^2, with m < 1/50 and ell <= 5/8,
would require 17/8 <= (4*50+69*68)/2500. -/
theorem independent : 8*(4*50+69*68) < 17*2500 := by decide
theorem smallLink : 8*(5*250+10*13) < 5*9*250 := by decide
theorem twoClones : 100*5*13 < 3*9*250 := by decide

def den : Int := 9*540371501481299682
def num : Int := 9*301237472486587007-5*540371501481299682
theorem oneClone :
    (1910462376553*den-num*1000000000000000)*200*500^3 >
    81*9^3*1000000000000000*den := by decide

theorem switch :
    3*13*250^2*den > 69*num*263^3 := by decide
theorem ratio (x y m : Int) :
    y*(m+x)^3-x*(m+y)^3 =
    (y-x)*(m*m*m-x*y*(3*m+x+y)) := by
  simp only [show (3:Nat) = 2+1 from rfl, Int.pow_succ, Int.pow_zero,Int.one_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc]
  simp only [←Int.mul_assoc]
  omega
#print axioms atChoice
#print axioms independent
#print axioms smallLink
#print axioms twoClones
#print axioms oneClone
#print axioms switch
#print axioms ratio
end Comp
