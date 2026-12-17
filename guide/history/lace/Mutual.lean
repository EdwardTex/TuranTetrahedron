import Payout
namespace Lace
open Finset
variable {V Y : Type} [Fintype V] [Fintype Y]
structure Prices (m : V → ℝ) (n : Y → ℝ) (E : Y → ℝ) (D : ℝ) where
  u : V → ℝ
  a : Y → V → ℝ
  base : Y → V → ℝ
  b : Y → ℝ
  k : Y → V → ℝ
  h : Y → ℝ
  nn : ∀ i, 0 ≤ u i
  cost : ∑ i, m i*u i^2 ≤ D
  a0 : ∀ j i, 0 ≤ a j i
  b0 : ∀ j, 0 ≤ b j
  L0 : ∀ j i, 0 ≤ base j i
  norm : ∀ j, ∑ i, m i*base j i = 1
  localCap : ∀ j i, (k j i)^2 ≤ (u i)^2+(b j)^2
  surplus : ∀ j, E j + 2*h j ≤ 2*(∑ i, m i*a j i*k j i)-(∑ i, m i*a j i)^2-(b j)^2

variable {m : V → ℝ} {n : Y → ℝ} {E : Y → ℝ} {R : V → ℝ} {D F : ℝ}
noncomputable def load (P : Prices m n E D) (i : V) := ∑ j, n j * P.a j i
noncomputable def incoming (P : Prices m n E D) (i : V) :=
  ∑ j, n j * (P.base j i + P.a j i)

def Fits (P : Prices m n E D) (Q : Prices n m R F) :=
  (∀ i j, P.a j i + P.base j i + Q.a i j + Q.base i j ≤ 1) ∧
  (∀ i, incoming P i ≤ 1 + Q.h i)

theorem massBound (P : Prices m n E D) (Q : Prices n m R F)
    (fit : Fits P Q) (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (sm : ∑ i, m i = 3) (sn : ∑ j, n j = 3) :
    ∑ i, m i*load P i^2 ≤ 2*(∑ i, m i*Q.h i) := by
  have both : ∀ i, 0 ≤ load P i ∧ load P i ≤ 2 := by
    intro i
    constructor
    · exact sum_nonneg (fun j _ => mul_nonneg (hn j) (P.a0 j i))
    · have bound : load P i + ∑ j, n j*Q.base i j ≤ ∑ j, n j := by
        unfold load
        rw [←sum_add_distrib]
        apply sum_le_sum
        intro j _
        rw [←mul_add]
        exact mul_le_of_le_one_right (hn j) (by linarith [fit.1 i j,P.L0 j i,Q.a0 i j])
      rw [Q.norm,sn] at bound
      linarith
  have eq : ∑ i, m i*incoming P i = 3+∑ i, m i*load P i := by
    have v : ∑ i, m i*(∑ j, n j*P.base j i) = 3 := by
      simp only [mul_sum]
      rw [sum_comm]
      apply Eq.trans _ sn
      apply sum_congr rfl
      intro j _
      calc
        _ = n j*∑ i, m i*P.base j i := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          ring
        _ = n j := by rw [P.norm,mul_one]
    unfold incoming load
    simp only [mul_add,sum_add_distrib,v]
  have use : ∑ i, m i*incoming P i ≤ ∑ i, m i*(1+Q.h i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (fit.2 i) (hm i)
  simp only [eq,mul_add,mul_one,sum_add_distrib,sm] at use
  calc
    _ ≤ 2*(∑ i, m i*load P i) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have a := both i
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a.2 a.1) (hm i)]
    _ ≤ _ := by linarith

theorem half (P : Prices m n E D) (Q : Prices n m R F)
    (fit : Fits P Q) (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (sm : ∑ i, m i = 3) (sn : ∑ j, n j = 3)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    -x^3*D + x^2*z*(∑ j, n j*E j) + 2*x^2*z*(∑ j, n j*P.h j)
      -2*x*z^2*(∑ i, m i*Q.h i) ≤ 0 := by
  let p := fun j => ((∑ i, m i*P.a j i)-P.b j)^2
  have f := compensate m n P.a P.u (fun j => E j+2*P.h j) p (fun i => -(load P i)^2)
    x z D hx hz hm hn P.cost
    (fun j => oneLink m (P.a j) P.u (P.k j) (P.b j) _ _ hm (P.a0 j) P.nn (P.b0 j)
      rfl (P.localCap j) (P.surplus j))
    (fun _ => by simp [load])
  have g : 0 ≤ ∑ j, n j*p j := sum_nonneg fun j _ => mul_nonneg (hn j) (sq_nonneg _)
  have k : 0 ≤ ∑ i, m i*(x*P.u i-z*(∑ j, n j*P.a j i))^2 :=
    sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  have r : ∑ j, n j*(E j+2*P.h j) = ∑ j, n j*E j + 2*(∑ j, n j*P.h j) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [r] at f
  simp only [mul_neg,sum_neg_distrib] at f
  linarith only [f,mul_nonneg hx k,mul_nonneg (show 0 ≤ x^2*z by positivity) g,
    mul_le_mul_of_nonneg_left (massBound P Q fit hm hn sm sn) (show 0 ≤ x*z^2 by positivity)]

theorem mutualBound (P : Prices m n E D) (Q : Prices n m R F)
    (pq : Fits P Q) (qp : Fits Q P)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (sm : ∑ i, m i = 3) (sn : ∑ j, n j = 3)
    (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    -x^3*D + x^2*z*(∑ j, n j*E j)+x*z^2*(∑ i, m i*R i)-z^3*F ≤ 0 := by
  linarith only [half P Q pq hm hn sm sn x z hx hz,half Q P qp hn hm sn sm z x hz hx]
#print axioms mutualBound

/-- An independent incoming set of mass l avoids B and T.
The rectangle of missing edges between the other parts has mass h. -/
theorem rectangle {a c h l : ℝ}
    (ua : a ≤ 1) (uc : c ≤ 1) (size : l = a+c) (loss : a*c ≤ h) :
    l ≤ 1+h := by
  linarith only [size,loss,mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr uc)]

theorem graphPrice {p d h k E aa bb cc ab ac bc : ℝ}
    (sa : aa ≤ 0) (sb : bb ≤ 1-p^2) (sc : cc ≤ 1-(1-d)^2)
    (sab : ab ≤ 1) (sac : ac ≤ 1-d-h) (sbc : bc ≤ k)
    (w : E = aa+bb+cc+2*(ab+ac+bc)-5) :
    E + 2*h ≤ 2*k-d^2-p^2 := by linarith

theorem strictColumn {a b u k : ℝ} (hb : 0 < b) (hu : 0 < u) (ha : 0 < a)
    (bound : k^2 ≤ u^2+b^2) : a*k < a*(u+b) := by
  apply mul_lt_mul_of_pos_left _ ha
  apply lt_of_not_ge
  intro bad
  linarith only [bound,mul_pos hu hb,mul_self_le_mul_self (add_pos hu hb).le bad]
#print axioms rectangle
#print axioms graphPrice
