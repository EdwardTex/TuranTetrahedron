import Std
namespace Cover
def bit (b : Bool) : Int := if b then 1 else 0
/-- If the four faces are not all present, two sampled D edges
    force a missing face. -/
theorem twoPairs : ∀ a b p q r s : Bool, (p && q && r && s) = false →
    bit a * bit b ≤ bit a * bit b * (4 - bit p - bit q - bit r - bit s) := by decide

/-- The cost at z remaining after removing the x-y defect. -/
theorem localCharge : ∀ a b c h : Bool, (h = true → (a || b || c) = true) →
    2*(bit a + bit b + bit c - bit h - bit a*(1-bit h)) ≥
    2*bit b*bit c + bit a*bit b + bit a*bit c := by decide

macro "normInt" : tactic => `(tactic| (
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
  try simp only [←Int.mul_assoc] at *
  omega))
theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem endpoint (a b : Int) :
   (a+b)*(a+b) = a*a + b*b + 2*a*b := by normInt

/-- Squared moment bound with integral weights. -/
theorem power (d B L : Int) (hd : 0 < d)
    (h : d*d*d + 8*B*B ≤ 4*d*L) : 2*d*B*B ≤ L*L := by
  have a := Int.mul_pos (Int.mul_pos hd hd) hd
  have b := sq B
  have r := Int.mul_self_le_mul_self (show 0 ≤ d*d*d + 8*B*B by
    rw [Int.mul_assoc 8 B B]
    omega) h
  have p := sq (d*d*d-8*B*B)
  have k : d*d*(2*d*B*B) ≤ d*d*(L*L) := by normInt
  exact Int.le_of_mul_le_mul_left k (Int.mul_pos hd hd)

/-- When t = (r-m)₊ and z = r sqrt(2d), the extra term
   multiplied by 2 is 3t z² - z³. -/
theorem splitCharge (t z : Int) :
    4*t*t*t - (3*t*z*z-z*z*z) = (z-2*t)*(z-2*t)*(z+t) := by normInt
#print axioms twoPairs
#print axioms localCharge
#print axioms endpoint
#print axioms power
#print axioms splitCharge
end Cover
