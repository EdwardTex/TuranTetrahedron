import Std

namespace Nine
theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

-- Here c is the total mass, e is ordered edge mass, t is triangle mass.
theorem triangle (c e t : Int) (h : e*(2*e-c*c) ≤ c*t) :
    c*c*(3*e-2*c*c) ≤ c*t := by
  have A := sq (e-c*c)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

theorem clique (c e t q : Int) (hc : 0 < c) (he : 0 < e) (ht : 0 ≤ t)
    (hd : 0 ≤ 3*e-2*c*c) (h : e*(2*e-c*c) ≤ c*t)
    (g : t*(3*t-c*e) ≤ 2*e*q) :
    (3*e-2*c*c)*(3*e-2*c*c) ≤ q := by
  have A := Int.mul_le_mul_of_nonneg_right h ht
  have B := Int.mul_le_mul_of_nonneg_left g (Int.le_of_lt hc)
  have Z := triangle c e t h
  have J := Int.le_of_mul_le_mul_left (show c*(c*(3*e-2*c*c)) ≤ c*t by
    simpa only [Int.mul_assoc] using Z) hc
  have K := Int.mul_le_mul_of_nonneg_left J (Int.mul_nonneg (Int.le_of_lt he) hd)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hc he)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at A B K ⊢
  simp only [←Int.mul_assoc] at A B K ⊢
  omega
theorem nine_gap (p r v b n : Int) (hn : n > 0) (hp : 9*p ≥ 5*n)
    (h : 3000000*p ≤ 1665891*n + 230000*(r+v-2*b)) :
    690000*(r+v-2*b) ≥ 2327*n ∧ r+v > 2*b := by omega
#print axioms clique
end Nine
