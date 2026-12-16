import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Parts of the quantitative stability argument. The integrals over
triples and the combinatorial reduction to these bounds are in README.zh.md. -/
namespace Rows
set_option maxHeartbeats 1200000
open Finset

/-- The fourth-position obstruction used for both kinds of charges. -/
theorem blocker (a b c d : Bool) (free : !(a && b && c && d) = true) :
    a.toNat * b.toNat ≤ (!c).toNat + (!d).toNat ∧
    a.toNat ≤ (!b).toNat + (!c).toNat + (!d).toNat ∧
    1 ≤ (!a).toNat + (!b).toNat + (!c).toNat + (!d).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | decide | contradiction

/-- Mass of two heavy rows paid for by a four-cycle or a common target. -/
theorem heavy (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 1/8 ≤ a+c) (g : 1/8 ≤ b+c) :
    1 ≤ 64 * (a*b) + 16*c := by
  by_cases t : c ≤ 1/8
  · nlinarith [mul_le_mul (show 1/8-c ≤ a by linarith) (show 1/8-c ≤ b by linarith)
      (by linarith : 0 ≤ 1/8-c) ha, sq_nonneg c]
  · linarith [mul_nonneg ha hb]

theorem light (l u v : ℝ) (hl : 0 ≤ l) (hs : l+u+v=1) :
    (l^3 + 3*l^2*(u+v) + 6*l*u*v)/3 ≤ l/2 := by
  have id : l/2 - (l^3 + 3*l^2*(u+v) + 6*l*u*v)/3 =
      l^3/6 + l*(u-v)^2/2 := by
    rw [show v = 1-l-u by linarith]
    ring
  linarith [mul_nonneg hl (sq_nonneg (u-v)), pow_nonneg hl 3]

theorem variance (o : ℝ) (h : o ≤ 1/4) : 9/16 ≤ (o-1)^2 := by
  nlinarith [sq_nonneg (o-1/4)]

theorem mono (m l K D V : ℝ) (hm : m ≤ l/2 + 64*K + 48*D)
    (hk : K ≤ 4*D) (hl : 9/16*l ≤ V) :
    m ≤ 8/9*V + 304*D := by linarith

/-- Finite Cauchy inequality with arbitrary nonnegative masses. -/
theorem cauchy {ι : Type} [Fintype ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (m : ℝ) (hm : ∑ i, w i = m) (hp : 0 < m) :
    (∑ i, w i * f i)^2 ≤ m * ∑ i, w i * f i ^ 2 := by
  let s := ∑ i, w i * f i
  have h : 0 ≤ ∑ i, w i * (m*f i-s)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have e : ∀ i, w i * (m*f i-s)^2 =
      m^2*(w i*f i^2) - 2*m*s*(w i*f i) + w i*s^2 := by intro i; ring
  simp_rw [e] at h
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul, hm] at h
  apply le_of_mul_le_mul_left _ hp
  unfold s at h
  linarith

theorem source {ι : Type} [Fintype ι] (w s d : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 12)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, s i ≤ d i)
    (D : ℝ) (charge : ∑ i, w i * (s i * d i) ≤ 4*D) :
    (∑ i, w i * s i)^2 ≤ 48*D := by
  have h : ∑ i, w i * s i ^ 2 ≤ ∑ i, w i * (s i * d i) := by
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd i) (hs i)) (hw i)
  linarith [cauchy w s hw 12 hm (by norm_num)]

theorem bound (p V P S m D R : ℝ) (count : 9*p = 5-V-P+S+m)
    (hm : m ≤ 8/9*V+304*D) (hs : S ≤ R) :
    9*p + P + V/9 ≤ 5 + R + 304*D := by linarith

theorem stability (p V P S m D R η B : ℝ) (count : 9*p = 5-V-P+S+m)
    (hm : m ≤ 8/9*V+304*D) (hs : S ≤ R) (hp : 5/9-η ≤ p)
    (hP : 0 ≤ P) (he : 0 ≤ η) (hb : B = 9*η+R+304*D) :
    V ≤ 9*B ∧ P + S + m ≤ 9*B := by constructor <;> linarith

theorem inversion (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) : b^2 ≤ a*b := by
  rw [sq]; exact mul_le_mul_of_nonneg_right h hb

/-- d_i bounds d(F_i,F) for the common symmetric diagram F.
The h_i are triangle inequalities along the two-step paths. -/
theorem rounding (d₀ d₁ d₂ e₀ e₁ e₂ t Z : ℝ)
    (hz : Z = e₀+e₁+e₂) (ht : t ≤ Z)
    (h₀ : d₀ ≤ t) (h₁ : d₁ ≤ t+e₁+e₂) (h₂ : d₂ ≤ t+e₀+e₁)
    (he₀ : 0 ≤ e₀) (he₂ : 0 ≤ e₂) :
    Z+d₀+d₁+d₂ ≤ 6*Z := by linarith

#print axioms blocker
#print axioms heavy
#print axioms light
#print axioms variance
#print axioms mono
#print axioms cauchy
#print axioms source
#print axioms bound
#print axioms stability
#print axioms inversion
#print axioms rounding
end Rows
