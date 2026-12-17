import Base
open Finset
namespace Lace
/- u(v) is the square root of the mass of missing old pairs charged at v.
b(y) is the square root of the missing mass in the designated middle colour. -/
theorem pairLoad {u b k : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (bd : k^2 ≤ u^2+b^2) : k ≤ u+b := by
  apply le_of_not_gt
  intro p
  linarith only [bd,mul_nonneg hu hb,mul_pos (sub_pos.mpr p)
    (show 0 < k+(u+b) by linarith)]

variable {V Y : Type} [Fintype V] [Fintype Y]
lemma oneLink (m a u k : V → ℝ) (b d E : ℝ)
    (hm : ∀ i, 0 ≤ m i) (ha : ∀ i, 0 ≤ a i)
    (hu : ∀ i, 0 ≤ u i) (hb : 0 ≤ b)
    (size : ∑ i, m i*a i = d)
    (localBd : ∀ i, k i ^ 2 ≤ u i ^ 2+b ^ 2)
    (sur : E ≤ 2*(∑ i, m i*a i*k i)-d^2-b^2) :
    E + (d-b)^2 ≤ 2*(∑ i, m i*a i*u i) := by
  have f : ∑ i, m i*a i*k i ≤ (∑ i, m i*a i*u i) + d*b := by
    rw [←size,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (pairLoad (hu i) hb (localBd i)) (mul_nonneg (hm i) (ha i))
  linarith

def bil {V Y : Type} [Fintype V] [Fintype Y] (m : V → ℝ) (n : Y → ℝ)
    (a : Y → V → ℝ) (u : V → ℝ) :=
  ∑ i, m i*(∑ j, n j*a j i)*u i
lemma exchange (m : V → ℝ) (n : Y → ℝ) (a : Y → V → ℝ) (u : V → ℝ) :
    (∑ j, n j*(2*∑ i, m i*a j i*u i)) = 2 * bil m n a u := by
  unfold bil
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem compensate (m : V → ℝ) (n : Y → ℝ) (a : Y → V → ℝ)
    (u : V → ℝ) (E penalty : Y → ℝ) (R : V → ℝ)
    (x z D : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (deficit : ∑ i, m i*u i^2 ≤ D)
    (links : ∀ j, E j + penalty j ≤ 2*∑ i, m i*a j i*u i)
    (reverse : ∀ i, R i + (∑ j, n j*a j i)^2 ≤ 0) :
    -x^3*D + x^2*z*(∑ j, n j*E j) + x*z^2*(∑ i, m i*R i) ≤
      -x*(∑ i, m i*(x*u i-z*(∑ j, n j*a j i))^2) - x^2*z*(∑ j, n j*penalty j) := by
  have l : (∑ j, n j*E j)+(∑ j, n j*penalty j) ≤ 2*bil m n a u := by
    rw [←exchange,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (links j) (hn j)
  have r : (∑ i, m i*R i)+(∑ i, m i*(∑ j, n j*a j i)^2) ≤ 0 := by
    rw [←sum_add_distrib]
    apply sum_nonpos
    intro i _
    rw [←mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (hm i) (reverse i)
  have ident : (∑ i, m i*(x*u i-z*(∑ j, n j*a j i))^2) =
      x^2*(∑ i, m i*u i^2)-2*x*z*bil m n a u+
        z^2*(∑ i, m i*(∑ j, n j*a j i)^2) := by
    unfold bil
    rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [ident]
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ x^2*z by positivity),
    mul_le_mul_of_nonneg_left r (show 0 ≤ x*z^2 by positivity),
    mul_le_mul_of_nonneg_left deficit (show 0 ≤ x^3 by positivity)]

lemma nearFront {x z t : ℝ} (hx : 0 ≤ x) (_hz : 0 ≤ z) (ht : 0 ≤ t) :
    -4*x^3*t^3/3+x^2*z*t^2-2*x*z^2*t/3 ≤ -23*x*z^2*t/48 := by
  linarith only [mul_nonneg (mul_nonneg hx ht) (sq_nonneg (8*x*t-3*z))]

lemma robust {x z t : ℝ} (hx : 0 ≤ x) (_hz : 0 ≤ z) (ht : 0 ≤ t) :
    -4*x^3*t^3/3+11*x^2*z*t^2/10-3*x*z^2*t/5 ≤ -x*z^2*t/3 := by
  have a := mul_nonneg (mul_nonneg hx ht) (sq_nonneg (80*x*t-33*z))
  linarith only [a,show 0 ≤ x*z^2*t by positivity]
#print axioms compensate
#print axioms oneLink
#print axioms nearFront
#print axioms robust
