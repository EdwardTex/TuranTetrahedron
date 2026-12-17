import Base
namespace Cloth
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (m : Mass V)
def amt (E : V → V → Prop) := ∑ i, ∑ j, if E i j then m.w i*m.w j else 0
def trim (E : V → V → Prop) (p q : V → Prop) := amt m (fun i j => p i ∧ q j ∧ E i j)
def pay (p : V → Prop) (f : V → ℝ) := ∑ i, if p i then 0 else m.w i * f i
def allV : V → Prop := fun _ => True
lemma pay_all (f : V → ℝ) : pay m allV f = 0 := by simp [pay,allV]
lemma vol_all : m.vol allV = 1 := by simp [Mass.vol,allV,m.total]
lemma charge (p : V → Prop) (f g h : V → ℝ) (a : ℝ)
    (ha : ∀ i, ¬p i → f i + g i + h i ≤ a) :
    pay m p f + pay m p g + pay m p h ≤ (1-m.vol p)*a := by
  rw [←m.comp]
  unfold pay Mass.vol
  rw [←sum_add_distrib,←sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases u : p i
  · simp [u]
  · simpa [u,mul_add] using mul_le_mul_of_nonneg_left (ha i u) (m.pos i).le
lemma remove (E : V → V → Prop) (p q : V → Prop) :
    amt m E ≤ trim m E p q + pay m p (out m E) + pay m q (inc m E) := by
  have src : pay m p (out m E) = amt m (fun i j => ¬p i ∧ E i j) := by
    apply sum_congr rfl
    intro i _
    by_cases h : p i <;> simp [h,out,Mass.vol,mul_sum,mul_ite]
  have dst : pay m q (inc m E) = amt m (fun i j => ¬q j ∧ E i j) := by
    unfold amt
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : q j <;> simp [h,inc,Mass.vol,mul_sum,mul_ite,mul_comm]
  rw [src,dst]
  unfold trim amt
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  have k := mul_pos (m.pos i) (m.pos j)
  by_cases a : p i <;> by_cases b : q j <;> by_cases c : E i j <;>
    simp [a,b,c] <;> linarith
lemma box (p q : V → Prop) : m.vol p*m.vol q = amt m (fun i j => p i ∧ q j) := by
  unfold Mass.vol amt
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases a : p i <;> simp [a,mul_sum,mul_ite]
lemma bound (E : V → V → Prop) (p q a b : V → Prop)
    (h : ∀ i j, p i → q j → E i j → a i ∧ b j) :
    trim m E p q ≤ m.vol a*m.vol b := by
  rw [box]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have := h i j
  have w := mul_pos (m.pos i) (m.pos j)
  split_ifs <;> first | tauto | linarith
lemma minus (E : V → V → Prop) (p a : V → Prop) (z : ∀ i, a i → p i)
    (h : ∀ i j, a i → a j → E i j → False) :
    trim m E p p ≤ m.vol p*m.vol p - m.vol a*m.vol a := by
  rw [le_sub_iff_add_le,box,box]
  unfold trim amt
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  have := h i j
  have := z i
  have := z j
  have w := mul_pos (m.pos i) (m.pos j)
  split_ifs <;> first | tauto | linarith
lemma by_col (E : V → V → Prop) (p q b : V → Prop) {a : ℝ}
    (h : ∀ i j, p i → q j → E i j → b j)
    (k : ∀ j, inc m E j ≤ a) :
    trim m E p q ≤ m.vol b*a := by
  unfold trim amt Mass.vol
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases v : b j
  · rw [if_pos v]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (k j) (m.pos j).le)
    unfold inc Mass.vol
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have w := mul_pos (m.pos j) (m.pos i)
    split_ifs <;> first | tauto | exact (mul_comm _ _).le | simp <;> linarith
  · have k' : ∀ i, ¬(p i ∧ q j ∧ E i j) := fun i x => v (h i j x.1 x.2.1 x.2.2)
    simp [v,k']
