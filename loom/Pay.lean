import Gram
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
namespace Loom
def r : ℝ := Real.sqrt 6
lemma rpos : 0 ≤ r := Real.sqrt_nonneg _
lemma rsq : r^2 = 6 := Real.sq_sqrt (by norm_num)
def C : ℝ := (18-2*r)/5
lemma cBound : 13/5 ≤ C := by
  have hh : 0 ≤ (r-5/2)^2 := sq_nonneg _
  unfold C
  nlinarith [rsq]
lemma signReal (a b : Int) (h : pos a b) : 0 ≤ (a:ℝ) + r*b := by
  have sq : (r*(b:ℝ))^2 = 6*(b:ℝ)^2 := by rw [mul_pow,rsq]
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨hb,ha⟩
  · have x : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have y : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    exact add_nonneg x (mul_nonneg rpos y)
  · have x : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have y : 6*(b:ℝ)*b ≤ (a:ℝ)*a := by exact_mod_cast hb
    rcases le_total 0 (r*(b:ℝ)) with u|u
    · exact add_nonneg x u
    have v := (sq_le_sq₀ (neg_nonneg.mpr u) x).mp (by rw [neg_sq,sq]; nlinarith)
    linarith
  · have x : 0 ≤ (b:ℝ) := by exact_mod_cast hb
    have y : (a:ℝ)*a ≤ 6*(b:ℝ)*b := by exact_mod_cast ha
    rcases le_total 0 (a:ℝ) with u|u
    · exact add_nonneg u (mul_nonneg rpos x)
    have v := (sq_le_sq₀ (neg_nonneg.mpr u) (mul_nonneg rpos x)).mp (by rw [neg_sq,sq]; nlinarith)
    linarith
abbrev Vec := L → ℝ
def point (a b : Pt) : Vec := fun k => ((a k:ℝ)+r*b k)/1000000
def dot (x y : Vec) : ℝ := ∑ k, x k*y k
def pay (q k : ℕ) : ℝ := 5 - 3*(q:ℝ)/2 + C*(k:ℝ)/4
lemma dot_eq (a b c d : Pt) :
    1000000000000 * dot (point a b) (point c d) =
      (unitGram a b c d : ℝ)+r*rootGram a b c d := by
  unfold dot point unitGram rootGram
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  linarith only [congrArg (fun t : ℝ => t*(b k:ℝ)*d k) rsq]
lemma payment (a b c d : Pt) (q k : ℕ) (h : test a b c d q k) :
    dot (point a b) (point c d) ≤ 6 * pay q k := by
  unfold test at h
  have hp := signReal _ _ h
  push_cast at hp
  unfold pay C
  linarith only [hp,dot_eq a b c d]

variable {X : Type} [Fintype X]
theorem aggregate (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (F : X → Vec) (q : X → X → ℕ) (k : X → ℕ)
    (h : ∀ i j, dot (F i) (F j) ≤ 6 * pay (q i j) (k i + k j)) :
    (∑ i, w i * ∑ j, w j * (q i j : ℝ))/6 - 5/9 ≤
        2*C*((∑ i, w i * (k i : ℝ))/36) := by
  have step (i : X) :
      (∑ l, F i l * ∑ j, w j * F j l) ≤
        30 - 9 * (∑ j, w j * (q i j : ℝ)) + (3*C/2)*((k i:ℝ) + ∑ j, w j*(k j:ℝ)) := by
    calc
      _ = ∑ j, w j * dot (F i) (F j) := by
        simp only [dot,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ j, w j * (6*pay (q i j) (k i+k j)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hw j)
      _ = 30*(∑ j, w j) - 9 * (∑ j, w j * (q i j : ℝ)) +
            (3*C/2)*((k i:ℝ)*(∑ j, w j) + ∑ j, w j*(k j:ℝ)) := by
        simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold pay; push_cast; ring
      _ = _ := by rw [ht]; ring
  have h0 : 0 ≤ ∑ i, w i * ∑ l, F i l * ∑ j, w j * F j l := by
    simp only [Finset.mul_sum _ _ (w _),← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro l _
    rw [← Finset.sum_mul]
    exact mul_self_nonneg _
  have summ := h0.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hw i))
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_left_comm (w _) (3*C/2),mul_left_comm (w _) 9,
    ← Finset.mul_sum,← Finset.sum_mul,ht] at summ
  linarith only [summ]
#print axioms aggregate
#print axioms payment
end Loom
