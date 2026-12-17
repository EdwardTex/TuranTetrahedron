import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace Ferrers
def cut (x : ℚ) := max x 0
def cost (L d : ℚ) := cut (L - d) ^ 2

theorem split (L d : ℚ) :
    cost L d = (L - d)^2 - cut (d - L)^2 := by
  unfold cost cut
  rcases le_total L d with h|h
  · rw [max_eq_right (by linarith : L-d ≤ 0), max_eq_left (by linarith : 0 ≤ d-L)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ L-d), max_eq_right (by linarith : d-L ≤ 0)]
    ring

theorem tangent (x y : ℚ) :
    cut x ^ 2 + 2 * cut x * (y - x) ≤ cut y ^ 2 := by
  unfold cut
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (max y 0)]
  rw [max_eq_left h]
  rcases le_total y 0 with k|k
  · rw [max_eq_right k]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h k]
  rw [max_eq_left k]
  nlinarith [sq_nonneg (x-y)]

variable {A B : Type} [Fintype A] [Fintype B]
-- Sorting the ones in each column to the largest row scores.
theorem column (u X Y : A → ℚ) (t : ℚ)
    (mass : ∑ i, Y i = ∑ i, X i)
    (ord : ∀ i, 0 ≤ (u i-t)*(Y i-X i)) :
    0 ≤ ∑ i, u i * (Y i-X i) := by
  have h := sum_nonneg (s := univ) (fun i _ => ord i)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, mass, sub_self, mul_zero, sub_zero] at h
  exact h

theorem sorting (L : ℚ) (X Y : A → B → ℚ) (d e : A → ℚ)
    (hx : ∀ i, ∑ j, X i j = d i) (hy : ∀ i, ∑ j, Y i j = e i)
    (mass : ∀ j, ∑ i, Y i j = ∑ i, X i j)
    (ord : ∀ j, ∃ t : ℚ, ∀ i, 0 ≤ (cut (d i-L)-t)*(Y i j-X i j)) :
    ∑ i, cost L (e i) ≤ (∑ i, cost L (d i)) + ∑ i, ((e i)^2-(d i)^2) := by
  have lin : 0 ≤ ∑ i, cut (d i-L) * (e i-d i) := by
    have h : 0 ≤ ∑ j, ∑ i, cut (d i-L) * (Y i j-X i j) := by
      apply sum_nonneg
      intro j _
      obtain ⟨t,ht⟩ := ord j
      exact column _ _ _ t (mass j) ht
    rw [sum_comm] at h
    simpa only [← mul_sum,sum_sub_distrib,hx,hy] using h
  have tot : ∑ i, e i = ∑ i, d i := by
    simp_rw [← hx, ← hy]
    rw [sum_comm, sum_comm (f := X)]
    simp_rw [mass]
  have aux : ∀ i, cost L (e i) + 2 * cut (d i-L) * (e i-d i) + 2*L*(e i-d i) ≤
      cost L (d i) + ((e i)^2-(d i)^2) := by
    intro i
    rw [split,split]
    linarith [tangent (d i-L) (e i-L)]
  have h := sum_le_sum (s := univ) (fun i _ => aux i)
  simp only [sum_add_distrib,mul_assoc,← mul_sum,sum_sub_distrib,tot,sub_self,mul_zero,add_zero] at h
  rw [sum_sub_distrib]
  linarith

-- One row at rank i = L-k, with w columns of outdegree ≤ i.
theorem slot (w L k : ℚ) (hk : 1 ≤ k) :
    (2*k-1)*L - (k-1/2)^2 ≤ cost L w + (2*k-1)*w := by
  have h := tangent (k-1/2) (L-w)
  rw [show cut (k-1/2) = k-1/2 from max_eq_left (by linarith)] at h
  unfold cost
  linarith

theorem slots (L : ℕ) (w : ℕ → ℚ) :
    2/3*(L:ℚ)^3 + L / 12 ≤ ∑ j ∈ range L,
      (cost L (w j) + (2*(j:ℚ)+1)*w j) := by
  have ident : ∀ n : ℕ, (∑ j ∈ range n,
      ((2*(j:ℚ)+1)*L - ((j:ℚ)+1/2)^2)) =
      n^2 * (L:ℚ) - (n:ℚ)^3/3 + n/12 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  have lb : ∀ j : ℕ, (2*(j:ℚ)+1)*L - ((j:ℚ)+1/2)^2 ≤
      cost L (w j) + (2*(j:ℚ)+1)*w j := by
    intro j
    linarith [slot (w j) L (j+1) (by simp)]
  have t := sum_le_sum (s := range L) (fun i _ => lb i)
  rw [ident L] at t
  linarith

theorem pay (p u v V I D : ℚ)
    (density : p ≤ 5/9 + 3*u*v*(u+v) - 3*V - 6*D)
    (sort : 2/3*(u+v)^3 ≤ V+2*I)
    (cover : 3*I ≤ 8*D) :
    p + 3/4 * (u+v)*(u-v)^2 + 15/8*V ≤ 5/9 := by
  linarith

theorem both (d u v V I J DA DB r s : ℚ)
    (density : d ≤ 3*u*v*(u+v) - 3*V - 6*(DA+DB))
    (sortA : 2/3*(u+v)^3 ≤ V+2*I) (sortB : 2/3*(u+v)^3 ≤ V+2*J)
    (pathsA : I ≤ DA+r) (pathsB : J ≤ DB+s) :
    d/6 + (5/24)*(u+v)^3 + (u+v)*(u-v)^2/8 + DB ≤ r ∧
    d/6 + (5/24)*(u+v)^3 + (u+v)*(u-v)^2/8 + DA ≤ s := by
  constructor <;> linarith

theorem charge (x y h k : ℚ) (hx : 0 ≤ h) (hy : 0 ≤ k) :
    min (x+h) (y+k) ≤ h+k+min x y := by
  rcases le_total x y with c|c
  · rw [min_eq_left c]
    exact le_trans (min_le_left _ _) (by linarith)
  · rw [min_eq_right c]
    exact le_trans (min_le_right _ _) (by linarith)

theorem overlap (i j : ℚ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    min i j ^ 2 ≤ i*j := by
  rcases le_total i j with h|h
  · rw [min_eq_left h, pow_two]
    exact mul_le_mul_of_nonneg_left h hi
  · rw [min_eq_right h, pow_two]
    exact mul_le_mul_of_nonneg_right h hj

theorem pressure_sq (a r j d : ℚ) (hd : 0 ≤ d) (h : d/6 ≤ r)
    (hcs : 2*r^2 ≤ a^2*j) : d^2 ≤ 18*a^2*j := by
  nlinarith [mul_nonneg (show 0 ≤ r-d/6 by linarith)
    (show 0 ≤ r+d/6 by linarith)]

#print axioms both
#print axioms pressure_sq
#print axioms charge
#print axioms overlap
#print axioms sorting
#print axioms slots
#print axioms pay
-- For columns j,k, the loss in their intersection after undoing the
-- nesting equals the smaller of the two differences.
theorem nested_gap (X Y : A → B → ℚ) (d e : A → ℚ)
    (hx : ∀ i, ∑ j, X i j = d i) (hy : ∀ i, ∑ j, Y i j = e i)
    (mass : ∀ j, ∑ i, Y i j = ∑ i, X i j)
    (nest : ∀ j k, ∑ i, Y i j * Y i k =
      min (∑ i, Y i j) (∑ i, Y i k)) :
    ∑ i, (e i ^ 2 - d i ^ 2) =
    ∑ j, ∑ k, min (∑ i, X i j * (1-X i k)) (∑ i, X i k * (1-X i j)) := by
  have sq (Z : A → B → ℚ) (f : A → ℚ) (hz : ∀ i, ∑ j, Z i j = f i) :
      ∑ i, f i ^ 2 = ∑ j, ∑ k, ∑ i, Z i j * Z i k := by
    rw [sum_comm (f := fun j k => ∑ i, Z i j * Z i k)]
    have aux (k : B) : ∑ j, ∑ i, Z i j * Z i k = ∑ i, f i * Z i k := by
      rw [sum_comm]
      simp_rw [← sum_mul,hz]
    simp_rw [aux]
    rw [sum_comm]
    simp_rw [← mul_sum,hz,pow_two]
  rw [sum_sub_distrib, sq Y e hy, sq X d hx, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [nest,mass,mass,← min_sub_sub_right]
  simp_rw [mul_sub,mul_one,sum_sub_distrib]
  simp only [mul_comm]

theorem skew (L w a : ℚ) (hL : 0 ≤ L) (hw : 0 ≤ w) (ha : L ≤ a) :
    L^3/4 ≤ a*cost L w + 4*w^3 := by
  rcases le_total L (2*w) with h|h
  · have pw : L^3 ≤ (2*w)^3 := pow_le_pow_left₀ hL h 3
    have h₁ : 0 ≤ a := by linarith
    have h₂ : 0 ≤ cost L w := by unfold cost; positivity
    linarith [mul_nonneg h₁ h₂,show 0 ≤ L^3 by positivity]
  · have h₁ : L^2/4 ≤ cost L w := by
      unfold cost cut
      rw [max_eq_left (by linarith : 0 ≤ L-w)]
      nlinarith [sq_nonneg (L/2-w)]
    have h₂ : 0 ≤ a := by linarith
    linarith [mul_le_mul_of_nonneg_left h₁ h₂,
      mul_le_mul_of_nonneg_right ha (sq_nonneg L),show 0 ≤ w^3 by positivity]

#print axioms nested_gap
#print axioms skew
end Ferrers
