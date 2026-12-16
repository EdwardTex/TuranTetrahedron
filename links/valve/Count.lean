import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Valve
noncomputable section
variable {V : Type} [Fintype V]

def sum3 (T : V → V → V → ℝ) := ∑ x, ∑ y, ∑ z, T x y z
def row (M : V → V → ℝ) (x : V) := ∑ y, M x y
def drift (M f : V → V → ℝ) :=
  ∑ x, ∑ y, M x y * (row M x - row M y) * (f x y)

def corner (D M : V → V → ℝ) (f : V → V → ℝ) (x y z : V) :=
  1 - 3 * (D x y * D x z) - M x y * M x z +
    M x y * M x z * (f x y + f x z)

theorem shift (T : V → V → V → ℝ) :
    (∑ x, ∑ y, ∑ z, T y z x) = sum3 T := by
  unfold sum3
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_comm)

theorem twice (M : V → V → ℝ) (f : V → V → ℝ)
    (sym : ∀ x y, M x y = M y x) (skew : ∀ x y, f y x = -f x y) :
    (∑ x, ∑ y, ∑ z, M x y * M x z * (f x y + f x z)) = drift M f := by
  have swap : (∑ x, ∑ y, ∑ z, M x y * M x z * (f x z)) =
      ∑ x, ∑ y, ∑ z, M x y * M x z * (f x y) := by
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have swap2 : (∑ x, ∑ y, M x y * row M y * (f y x)) =
      ∑ x, ∑ y, M x y * row M x * (f x y) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [sym y x]
  have aux : ∀ x y z, M x y * M x z * (f x y + f x z) =
      M x y * M x z * (f x y) + M x y * M x z * (f x z) := by
    intros; ring
  have aux2 : ∀ x y, M x y * (row M x - row M y) * (f x y) =
      M x y * row M x * (f x y) + M x y * row M y * (f y x) := by
    intro x y; rw [skew x y]; ring
  unfold drift
  simp only [aux,aux2,sum_add_distrib]
  rw [swap,swap2]
  simp only [row, mul_sum, sum_mul]

theorem count (D M : V → V → ℝ) (f : V → V → ℝ) (H : V → V → V → ℝ)
    (sym : ∀ x y, M x y = M y x) (skew : ∀ x y, f y x = -f x y)
    (loc : ∀ x y z, 3 * H x y z ≤
      corner D M f x y z + corner D M f y z x + corner D M f z x y) :
    sum3 H + 3 * (∑ x, row D x ^ 2) + (∑ x, row M x ^ 2) ≤
      (Fintype.card V : ℝ)^3 + drift M f := by
  let T := corner D M f
  have a : 3 * sum3 H ≤ sum3 T + sum3 T + sum3 T := by
    have b := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun z _ => loc x y z
    have u : (∑ x, ∑ y, ∑ z, T z x y) = sum3 T :=
      (shift (fun i j k => T j k i)).trans (shift T)
    change (∑ x, ∑ y, ∑ z, 3 * H x y z) ≤
      ∑ x, ∑ y, ∑ z, (T x y z + T y z x + T z x y) at b
    simp only [sum_add_distrib] at b
    rw [u,shift T] at b
    simpa only [sum3,mul_sum] using b
  have squares (L : V → V → ℝ) : (∑ x, ∑ y, ∑ z, L x y * L x z) =
      ∑ x, row L x ^ 2 := by
    simp only [row, pow_two, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_comm
  have g : sum3 T = (Fintype.card V : ℝ)^3 - 3 * (∑ x, row D x ^ 2)
      - (∑ x, row M x ^ 2) + drift M f := by
    simp only [sum3,T,corner,sum_add_distrib,sum_sub_distrib]
    rw [twice M f sym skew,squares M,← squares D]
    simp only [mul_sum,sum_const,card_univ,nsmul_eq_mul]
    ring
  linarith

theorem winding (q m : ℝ) :
    3*q^2 + m^2 = 4/9 + (2/3)*(q-1/3) + (2/3)*(2*q+m-1) +
      3*(q-1/3)^2 + (m-1/3)^2 := by ring

theorem integerFloor (x k : ℤ) : (2*k+1)*x-k*(k+1) ≤ x^2 := by
  have h : 0 ≤ (x-k)*(x-k-1) := by
    rcases le_or_gt x k with p|p
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith

theorem finiteBound (n k A target e q2 m2 d slack : ℤ)
    (sumq : (2*k+1)*A-n*k*(k+1) ≤ q2)
    (summ : (2*k+1)*(n^2-2*A)-n*k*(k+1)+slack ≤ m2)
    (ledger : 6*e + 3*A + 3*q2 + m2 ≤ n^3 + 2*d)
    (compare : 2*d ≤ (2*k+4)*(A-target)+slack) :
    6*e ≤ n^3-(2*k+4)*target-(2*k+1)*n^2+4*n*k*(k+1) := by
  linarith

theorem pairOfSigns (u v : ℝ) (h : 1 ≤ u+v) (hu : u ≤ 1) (hv : v ≤ 1) :
    0 ≤ u ∧ 0 ≤ v := by constructor <;> linarith

#print axioms finiteBound
#print axioms pairOfSigns
#print axioms count
#print axioms winding
#print axioms integerFloor
end
end Valve
