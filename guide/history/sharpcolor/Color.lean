import Std
namespace SharpColor

theorem sq (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

-- With mF represented by y/v. The sample is chosen with |mF-1.6| ≤ 0.045.
theorem small (y v : Int) (hv : v>0)
   (lo : 311*v ≤ 200*y) (hi : 200*y ≤ 329*v) :
   12*v*v+5*y*y < 16*y*v := by
  have p := Int.mul_nonneg (show 0 ≤ 200*y-311*v by omega) (show 0 ≤ 329*v-200*y by omega)
  have t := Int.mul_pos hv hv
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem middle (f v : Int) (hv : v>0) (lo : 9*v ≤ 100*f) (hi : f ≤ v) :
    625*f*f < 900*f*v-72*v*v := by
  have p := Int.mul_nonneg (show 0 ≤ 100*f-9*v by omega) (show 0 ≤ v-f by omega)
  have t := Int.mul_pos hv hv
  have r := Int.mul_nonneg (show 0 ≤ 100*f-9*v by omega) (show 0 ≤ v by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem large1 (f v : Int) (hv : v>0) (lo : v ≤ f) (hi : f ≤ 2*v) :
   15*f*f < 48*f*v-32*v*v := by
  have p := Int.mul_nonneg (show 0 ≤ f-v by omega) (show 0 ≤ 2*v-f by omega)
  have t := Int.mul_pos hv hv
  have r := Int.mul_nonneg (show 0 ≤ f-v by omega) (show 0 ≤ v by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem large2 (f v : Int) (lo : 2*v ≤ f) (hi : f ≤ 4*v) :
   15*f*f ≤ 4*f*f+64*f*v-80*v*v := by
  have p := Int.mul_nonneg (show 0 ≤ 11*f-20*v by omega) (show 0 ≤ 4*v-f by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem path (m a b p k h : Int) :
   let d := m-b-p
   let I := 2*m*m+2*m*a-a*a-a-b*b+b-p*p+p-2*m
   let Q := (m-a)*(m-k)+b*(m-p)+m*p+h
   2*(m*I+2*(m-1)*Q-5*m*m*(m-1)) =
   m*m - (2*m-1)*d*d - (b-p)*(b-p) -
   2*m*a*(a-1)+4*(m-1)*(h-k*(m-a)) := by
  dsimp
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

theorem bound (m d b p g : Int) (hm : 18 ≤ m)
    (h1 : g ≤ 2 ∨ (g ≤ 6 ∧ (d ≤ -2 ∨ 2 ≤ d ∨ m-3 ≤ b-p ∨ m-3 ≤ p-b))) :
    2*(m*m - (2*m-1)*d*d - (b-p)*(b-p) + 2*(m-1)*g) ≤ 3*m*(m-1) := by
  have t := Int.mul_nonneg (show 0 ≤ m-18 by omega) (show 0 ≤ m by omega)
  have e := Int.mul_nonneg (show 0 ≤ 2*m-1 by omega) (sq d)
  have j := sq (b-p)
  rcases h1 with hh|⟨hh,hd⟩
  · have x := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 2-g by omega)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  have x := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 6-g by omega)
  by_cases h : d ≤ -2 ∨ 2 ≤ d
  · have z : 0 ≤ d*d-4 := by
      rcases h with l|l
      · have s := Int.mul_nonneg_of_nonpos_of_nonpos (show d-2 ≤ 0 by omega) (show d+2 ≤ 0 by omega)
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
      · have s := Int.mul_nonneg (show 0 ≤ d-2 by omega) (show 0 ≤ d+2 by omega)
        simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
    have w := Int.mul_nonneg (show 0 ≤ 2*m-1 by omega) z
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  have z : 0 ≤ (b-p)*(b-p)-(m-3)*(m-3) := by
    by_cases l : m-3 ≤ b-p
    · have s := Int.mul_nonneg (show 0 ≤ b-p-(m-3) by omega) (show 0 ≤ b-p+(m-3) by omega)
      simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
    have s := Int.mul_nonneg_of_nonpos_of_nonpos (show b-p-(m-3) ≤ 0 by omega) (show b-p+(m-3) ≤ 0 by omega)
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm, Int.mul_left_comm,Int.mul_assoc] at * <;> simp only [←Int.mul_assoc] at * <;> omega

#print axioms small
#print axioms middle
#print axioms large1
#print axioms large2
#print axioms path
#print axioms bound
end SharpColor
