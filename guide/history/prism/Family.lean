import Move
open Finset
namespace Prism
set_option maxHeartbeats 2000000
-- Vertex i on the small side sends to a point of group j exactly if i=j.
def alternating {I : Type} (i j a b : I) :=
  (i = a ∧ j = b ∧ i ≠ j) ∨ (i = b ∧ j = a ∧ i ≠ j)
theorem hit {I : Type} [LinearOrder I] (i j a b : I) (h : alternating i j a b) :
    (i < j ∧ (i = a ∨ i = b)) ∨ (j < i ∧ (j = a ∨ j = b)) := by
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩ <;> rcases lt_or_gt_of_ne h with k|k <;> tauto

theorem size {I : Type} [Fintype I] [LinearOrder I] (n : ℕ) (hn : Fintype.card I = n+1) :
    2 * (∑ i : I, ∑ j : I, if i < j then n else 0) = (n+1)*n*n := by
  have pair (i j : I) : (if i < j then n else 0) + (if j < i then n else 0) =
      if i = j then 0 else n := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  simp_rw [←sum_add_distrib,pair]
  have row (i : I) : (∑ j : I, if i = j then 0 else n) = n*n := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp only [if_true,add_zero]
    rw [sum_congr (s₂:=univ.erase i) rfl (g:=fun _ => n)
      (fun j hj => if_neg (mem_erase.mp hj).1.symm)]
    simp [hn]
  simp [row,hn,mul_assoc]

theorem limit {c : ℝ} (h : ∀ n : ℕ, 0 < n → 2*c*(n:ℝ)^3 ≤ (n+1:ℝ)*n*n) :
    c ≤ 1/2 := by
  by_contra! hc
  have p : 0 < 2*c-1 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(2*c-1))
  have hn' : (0:ℝ) < n := (by positivity : 0 < 1/(2*c-1)).trans hn
  have hp := (div_lt_iff₀ p).mp hn
  have t := h n (by exact_mod_cast hn')
  linarith only [t,mul_lt_mul_of_pos_right hp (pow_pos hn' 2)]
#print axioms hit
#print axioms size
#print axioms limit
end Prism
namespace Prism
open Finset
set_option maxHeartbeats 2000000
-- Opposite two-step paths have equal mass if all sources on a side
-- have the same outdegree. R is the product of the two outdegrees.
theorem regular {I : Type} (S : Finset I) (w : I → ℝ) (m : I → I → ℝ)
    {R D M : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (ha : 0 < ∑ i ∈ S,w i)
    (row : ∀ i ∈ S, ∑ j ∈ S,w j*m i j = R)
    (sym : ∀ i ∈ S,∀ j ∈ S,m i j = m j i)
    (price : (∑ i ∈ S,∑ j ∈ S, w i*w j*m i j*m j i) ≤ 2*M*D) :
    R^2 ≤ 2*M*D := by
  let a := ∑ i ∈ S,w i
  have tot : a*R^2 ≤ a*(∑ i ∈ S,∑ j ∈ S, w i*w j*m i j*m j i) := by
    conv_lhs => unfold a;rw [sum_mul]
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have main : 0 ≤ ∑ j ∈ S, w j*(a*m i j - R)^2 :=
      sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)
    have h : (∑ j ∈ S, w j*(a*m i j - R)^2) =
        a^2*(∑ j ∈ S,w j*m i j^2) - 2*a*R*(∑ j ∈ S,w j*m i j) + R^2*(∑ j ∈ S,w j) := by
      conv_rhs =>
        lhs
        lhs
        rw [mul_sum]
      conv_rhs => lhs; rhs; rw [mul_sum]
      conv_rhs => rhs; rw [mul_sum]
      rw [←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl fun j hj => by ring
    rw [h,row i hi] at main
    have k : R^2 ≤ a*(∑ j ∈ S,w j*m i j^2) := by
      apply le_of_mul_le_mul_left _ ha
      unfold a at *
      linarith only [main]
    have eq : (∑ j ∈ S,w i*w j*m i j*m j i) = w i*(∑ j ∈ S,w j*m i j^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [sym i hi j hj];ring
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left k (hw i hi)]
  exact (le_of_mul_le_mul_left tot ha).trans price

lemma sharp {l u v : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) (hv : u ≤ v) (D : ℝ)
    (k : (u*v)^2 ≤ 2*v*D) (hd : 0 ≤ D) : l^3 ≤ 2*D := by
  rcases hl.eq_or_lt with e|e
  · rw [←e];simp [hd]
  apply le_of_mul_le_mul_left _ ((e.trans_le hu).trans_le hv)
  linarith only [k, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2)
    (sq_nonneg v),mul_le_mul_of_nonneg_right (hu.trans hv)
    (mul_nonneg (sq_nonneg l) ((hl.trans hu).trans hv))]
#print axioms regular
#print axioms sharp
end Prism
