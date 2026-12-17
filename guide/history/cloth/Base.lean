import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Cloth
noncomputable section
open Finset
open scoped Classical
variable {V : Type} [Fintype V]
structure Mass (V : Type) [Fintype V] where
  w : V → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
def Mass.vol (m : Mass V) (p : V → Prop) : ℝ := ∑ i, if p i then m.w i else 0
variable (m : Mass V) (p q : V → Prop)
lemma Mass.nn : 0 ≤ m.vol p := by
  apply sum_nonneg
  intro i _
  split
  · exact (m.pos i).le
  · exact le_rfl
lemma Mass.ub : m.vol p ≤ 1 := by
  rw [←m.total]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact (m.pos i).le
lemma Mass.inc (h : ∀ i, p i → q i) : m.vol p ≤ m.vol q := by
  apply sum_le_sum
  intro i _
  have := h i
  split_ifs <;> first | exact le_rfl | exact (m.pos i).le | tauto
lemma Mass.disjoint (h : ∀ i, p i → q i → False) : m.vol p + m.vol q ≤ 1 := by
  unfold vol
  rw [←sum_add_distrib, ←m.total]
  apply sum_le_sum
  intro i _
  have := h i
  split_ifs <;> simp
  all_goals first | tauto | exact (m.pos i).le
lemma Mass.meet (h : 1 < m.vol p + m.vol q) : ∃ i, p i ∧ q i := by
  by_contra! hh
  exact (not_le.mpr h) (m.disjoint p q hh)
lemma Mass.comp : m.vol (fun i => ¬p i) = 1 - m.vol p := by
  rw [eq_sub_iff_add_eq, ←m.total]
  unfold vol
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]
lemma Mass.any (h : 0 < m.vol p) : ∃ i, p i := by
  by_contra! hh
  simp [vol,hh] at h
include m in
lemma Mass.one : ∃ i : V, True := by
  have := m.total
  exact m.any (fun _ => True) (by simp [vol,this])
lemma Mass.add (h : ∀ i, p i → q i → False) :
    m.vol (fun i => p i ∨ q i) = m.vol p + m.vol q := by
  unfold vol
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := h i
  by_cases hp : p i <;> by_cases hq : q i <;> first | tauto | simp [hp,hq]
def out (m : Mass V) (E : V → V → Prop) (i : V) := m.vol (E i)
def inc (m : Mass V) (E : V → V → Prop) (i : V) := m.vol (fun j => E j i)
lemma cap (E : V → V → Prop) (p q : V → Prop)
    {a b : ℝ} (ha : ∀ i, p i → a ≤ out m E i)
    (hb : ∀ j, q j → inc m E j ≤ b) (hc : ∀ i j, p i → E i j → q j) :
    m.vol p * a ≤ m.vol q * b := by
  classical
  unfold Mass.vol
  rw [sum_mul,sum_mul]
  calc
    _ ≤ ∑ i, ∑ j, if p i ∧ E i j then m.w i * m.w j else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : p i
      · simpa [hi, out, Mass.vol, mul_sum, mul_ite] using
          mul_le_mul_of_nonneg_left (ha i hi) (m.pos i).le
      · simp [hi]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      by_cases hj : q j
      · rw [if_pos hj]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb j hj) (m.pos j).le)
        unfold inc Mass.vol
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        have := m.pos i
        have := m.pos j
        split_ifs <;> first | tauto | exact (mul_comm _ _).le | simp | positivity
        all_goals exact mul_nonneg (m.pos j).le (m.pos i).le
      · have he : ∀ i, ¬(p i ∧ E i j) := fun i h => hj (hc i j h.1 h.2)
        simp [hj, he]
