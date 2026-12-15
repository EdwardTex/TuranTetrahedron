import Std
namespace Lift
def num : Int := 6053530130996449121662107919173531119
def den : Int := 10859130661642128402938056554572409752
theorem compare : 557459*den < num*10^6 ∧ num*10^12 < 557459921942*den ∧
    num*1389500565297906602501577353944220963058626943699506479235402784000 <
      den*774591033294754058531378440367481711951122152378531913120437661789 := by decide

-- Clear a common denominator in the sums of A and B and the scaled correction.
theorem blocked (a b y z : Int) (hs : 9*a > 5*b) (hc : 9*y ≥ 5*z) :
    9*(a+y) > 5*(b+z) := by omega

theorem obstruction (a b y z : Int)
    (hs : 10^6*(9*a-5*b) ≥ 9*1904*b)
    (hc : 9*y ≥ 5*z)
    (hBound : 10^6*(9*(a+y)-5*(b+z)) ≤ 9*(b+z)) :
    z ≥ 1903*b := by omega

theorem floor (a b y z : Int) (hb : 0 < b)
    (hs : 10^6*(9*a-5*b) ≥ 9*1904*b)
    (hc : 9*y ≥ 5*z)
    (h : 100000*z ≤ 17*b) :
    10^6*(9*(a+y)-5*(b+z)) ≥ 9*1903*(b+z) := by omega

-- Accumulated numerator and denominator after clearing rational weights.
theorem combine (a b q n : Int) (hb : 0 < b) (hn : 0 < n)
    (hrow : a*den ≤ b*num) (hmean : q*b ≤ a*n) :
    q*den ≤ n*num := by
  have hm := Int.mul_le_mul_of_nonneg_right hmean (show 0 ≤ den by decide)
  have hr := Int.mul_le_mul_of_nonneg_right hrow (Int.le_of_lt hn)
  have hh : q*den*b ≤ n*num*b := by
    rw [Int.mul_right_comm q den b, Int.mul_right_comm a n den] at *
    rw [Int.mul_comm n num, Int.mul_right_comm num n b, Int.mul_comm num b]
    exact Int.le_trans hm hr
  exact Int.le_of_mul_le_mul_right hh hb
#print axioms combine
end Lift

namespace Lift
def A : Int := 1182899768814124448395360175948771445006144
def B : Int := 2121945403946201107347299126390267411486160
def U : Int := 2254481365606521581860440096
def V : Int := 4049530392131481600000000000
def M : Int := 56000*10^22
def K : Int := 471*10^35
theorem calibration : 10^6*(9*A-5*B) > 9*1904*B ∧ 9*U ≥ 5*V ∧ 100000*K*V < 17*M*B ∧
    10^12*(M*A+K*U)>557459921850*(M*B+K*V) ∧
    10^10*(num*(M*B+K*V)-den*(M*A+K*U)) < den*(M*B+K*V) := by decide
theorem outer : (675952117344 : Int) < 8*56*1730000000 ∧
    675958702608 < 7*56*1730000000 ∧
    581270000000 < 6*56*1730000000 ∧
    484390000000 < 5*56*1730000000 ∧
    387510000000 < 4*56*1730000000 ∧
    290630000000 < 3*56*1730000000 ∧
    193750000000 < 2*56*1730000000 ∧
    96870000000 < 56*1730000000 := by decide
#print axioms obstruction
#print axioms calibration
end Lift

namespace Lift
theorem zero_energy (a b c d e f g h i j : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hz : 3*a+18*b+45*c+18*d+90*e+60*f+180*g+45*h+180*i+90*j = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ j=0 := by omega
#print axioms zero_energy
end Lift
