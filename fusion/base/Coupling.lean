import Std
namespace Coupling
/-- For q >= 5/9, variance bound q(2/3-q) <= 5/81, with common scale m. -/
theorem spectral (q m : Int) (hm : 0 ≤ m) (hq : 5*m ≤ 9*q) :
    81*q*(2*m-3*q) ≤ 15*m*m := by
  have t := Int.mul_nonneg (show 0 ≤ 9*q-5*m by omega) (show 0 ≤ 27*q-3*m by omega)
  simp only [Int.mul_sub, Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega
/-- g=K_z(f,f). Both moves 1-g/2 ± 3f/4 are allowed. -/
theorem admissible (f g m : Int) (h : 2*g ≤ m) (a : -m ≤ f) (b : f ≤ m) :
    0 ≤ 4*m-2*g+3*f ∧ 0 ≤ 4*m-2*g-3*f := by omega
/-- A common denominator for E(f), E(g), K(g,g,g), and norm(g)^2.
Sum the two nonnegative cubics and multiply by 16. -/
theorem average (ef eg kg v : Int)
    (p : 0 ≤ 24*eg - 4*kg + 54*ef - 27*v)
    (q : -3*eg ≤ 2*kg) (r : 4*eg ≤ v) : 13*v ≤ 36*ef := by omega
/-- Any polarization of a quadratic form vanishing on the kernel vanishes there. -/
theorem polar (a b c : Int) (ha : a=0) (hb : b=0)
    (hs : a+b+2*c=0) : c=0 := by omega
#print axioms spectral
#print axioms admissible
#print axioms average
#print axioms polar
end Coupling
