import Std
namespace Surplus

theorem square (a : Int) : 0 ≤ a*a := by
  rcases Int.le_total 0 a with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem tangent (p b y : Int) (hb : 0 ≤ b) (hp : b ≤ p) :
    2*y*b-y*y ≤ b*p := by
  have h := square (b-y)
  have k := Int.mul_nonneg hb (show 0 ≤ p-b by omega)
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,
    Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  omega

structure Item where
  w : Int
  b : Int
  p : Int
  hw : 0 ≤ w
  hb : 0 ≤ b
  hp : b ≤ p

def mass : List Item → Int
| [] => 0
| i::l => i.w+mass l
def gain : List Item → Int
| [] => 0
| i::l => i.w*i.b+gain l
def charge : List Item → Int
| [] => 0
| i::l => i.w*(i.b*i.p)+charge l

theorem linear (l : List Item) (y : Int) :
    2*y*gain l - y*y*mass l ≤ charge l := by
  induction l with
  | nil => simp [gain, mass, charge]
  | cons i l ih =>
    have h := Int.mul_le_mul_of_nonneg_left (tangent i.p i.b y i.hb i.hp) i.hw
    simp only [gain, mass, charge, Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega

theorem budget (l : List Item) (W D T : Int) (hw : mass l ≤ W) (hn : 0 ≤ W)
    (hc : charge l ≤ 10*D+T) (ht : 3*T ≤ 10*D) :
    3*gain l*gain l ≤ 40*W*D := by
  -- Use the variable y = gain/W after clearing denominators.
  have h : ∀ m : List Item,
      2*gain l*W*gain m-gain l*gain l*mass m ≤ W*W*charge m := by
    intro m
    induction m with
    | nil => simp [gain,mass,charge]
    | cons i m ih =>
      have b := Int.mul_nonneg hn i.hb
      have p := Int.mul_le_mul_of_nonneg_left i.hp hn
      have v := Int.mul_le_mul_of_nonneg_left (tangent _ _ (gain l) b p) i.hw
      simp only [gain,mass,charge,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
        Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at *
      simp only [←Int.mul_assoc] at *
      omega
  have r := h l
  have s := Int.mul_le_mul_of_nonneg_left hw (square (gain l))
  have t := Int.mul_le_mul_of_nonneg_left (show 3*charge l ≤ 40*D by omega) (square W)
  by_cases h0 : W=0
  · have z : ∀ m : List Item, mass m ≤ 0 → gain m = 0 := by
      intro m
      induction m with
      | nil => simp [gain]
      | cons i m ih =>
        have a : 0 ≤ mass m := by
          clear ih
          induction m with
          | nil => simp [mass]
          | cons j m hj => exact Int.add_nonneg j.hw hj
        have b := i.hw
        simp only [mass,gain]
        intro u
        rw [show i.w=0 by omega, ih (by omega)]
        simp
    rw [z l (by omega),h0]
    simp
  apply Int.le_of_mul_le_mul_left _ (show 0 < W by omega)
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at *
  simp only [←Int.mul_assoc] at *
  rw [Int.mul_comm W 2] at r
  rw [Int.mul_comm (W*W) 3] at t
  rw [Int.mul_comm W 3]
  simp only [Int.mul_assoc] at *
  omega

#print axioms budget
end Surplus
