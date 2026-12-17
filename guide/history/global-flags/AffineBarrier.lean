import Std
namespace Barrier
/-- Entries are positive multiplicities and cleared row slacks. -/
def total : List (Int × Int) → Int
 | [] => 0
 | (m,x) :: xs => m*x + total xs

def admissible (s : List (Int × Int)) :=
  ∀ v ∈ s, 0 < v.1 ∧ 0 ≤ v.2

theorem nonneg {s : List (Int × Int)} (h : admissible s) : 0 ≤ total s := by
  induction s with
  | nil => exact Int.le_refl _
  | cons v s ih =>
    obtain ⟨m,x⟩ := v
    have a := h (m,x) (by simp)
    have b := ih (fun t ht => h t (by simp [ht]))
    exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt a.left) a.right) b

theorem vanish {s : List (Int × Int)} (h : admissible s)
    (hz : total s = 0) : ∀ v ∈ s, v.2 = 0 := by
  induction s with
  | nil => simp
  | cons v s ih =>
    obtain ⟨m,x⟩ := v
    have a := h (m,x) (by simp)
    have b : admissible s := fun t ht => h t (by simp [ht])
    have y := nonneg b
    simp only [total] at hz
    have hx : x=0 := by
      apply Classical.byContradiction
      intro hn
      have g : 0 ≤ x := a.right
      have hh := Int.mul_pos (show 0 < m from a.left) (show 0 < x by omega)
      omega
    rw [hx, Int.mul_zero] at hz
    have hs := ih b (by omega)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | q
    · exact hx
    · exact hs t q

/-- The coefficient of the linear term in a weighted affine row sum.
Here z0 is the signed-witness evaluation of the constant term. -/
theorem slope {s : List (Int × Int)} {z0 : Int} (h : admissible s)
    (hz : z0 = 0) (hd : total s + z0 = 0) :
    ∀ v ∈ s, v.2 = 0 := vanish h (by omega)

/-- The eighth-order marked coefficient is forced by a null witness. -/
theorem forced (q r d x : Int) (hd : 4*x+27*d=0) (h : q*d=r*x) (hp : d≠0) :
    4*q = -27*r := by
  have ha : (4*q+27*r)*d=0 := by
    calc
      (4*q+27*r)*d = r*(4*x+27*d) := by
        rw [Int.add_mul,Int.mul_assoc,h,Int.mul_add]
        simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      _ = 0 := by rw [hd, Int.mul_zero]
  have hb := Int.mul_eq_zero.mp ha
  omega
#print axioms forced
theorem sixType :
    4*56*(9*22284-5*42875)*187578125+27*821332224*42875 > (0:Int) := by decide
#print axioms vanish
#print axioms slope
#print axioms sixType
end Barrier
