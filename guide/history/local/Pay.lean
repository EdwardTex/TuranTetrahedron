import Std
namespace Pay
-- x, y, z count missed light triples with the single ordinary vertex
-- in parts A0, B, C0. h and e count heavy and all-special misses.
theorem bound (a x y z h e : Nat) (ha : 4 ≤ a)
    (first : h = 0 → x ≥ 2 ∨ y ≥ 2 ∨ z ≥ 2)
    (second : h = 0 → y = 0 → z = 0 → e ≥ 2) :
    2*(a+2) ≤ 2*(a+2)*h + a*x + (a+2)*(y+z) + 2*e := by
  by_cases H : h = 0
  · rcases first H with X | Y | Z
    · have lx := Nat.mul_le_mul_left a X
      by_cases g : y + z = 0
      · have := second H (by omega) (by omega)
        omega
      · have := Nat.mul_le_mul_left (a+2) (show 1 ≤ y+z by omega)
        omega
    · have := Nat.mul_le_mul_left (a+2) (show 2 ≤ y+z by omega)
      omega
    · have := Nat.mul_le_mul_left (a+2) (show 2 ≤ y+z by omega)
      omega
  · have := Nat.mul_le_mul_left (2*(a+2)) (show 1 ≤ h by omega)
    omega
#print axioms bound
end Pay
