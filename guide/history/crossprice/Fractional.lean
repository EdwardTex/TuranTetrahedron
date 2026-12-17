import Sharp
namespace Fractional
noncomputable section
set_option maxHeartbeats 2000000
open Finset
variable {V : Type} [Fintype V]
structure Law (V : Type) [Fintype V] where
  w : V → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

namespace Law
variable (μ : Law V)
def avg (a : V → ℝ) := ∑ i, μ.w i * a i
@[simp] lemma const (t : ℝ) : μ.avg (fun _ => t) = t := by
  unfold avg; rw [← sum_mul,μ.mass,one_mul]
lemma mono {a b : V → ℝ} (h : ∀ i, a i ≤ b i) : μ.avg a ≤ μ.avg b :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)
lemma nonneg {a : V → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ μ.avg a :=
  sum_nonneg fun i _ => mul_nonneg (μ.pos i) (h i)
lemma le {a : V → ℝ} {t : ℝ} (h : ∀ i, a i ≤ t) : μ.avg a ≤ t :=
  (μ.mono h).trans_eq (μ.const t)
lemma swap (a : V → V → ℝ) :
    μ.avg (fun i => μ.avg (a i)) = μ.avg (fun j => μ.avg (fun i => a i j)) := by
  unfold avg; simp only [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
@[simp] lemma add (a b : V → ℝ) :
    μ.avg (fun i => a i + b i) = μ.avg a + μ.avg b := by
  simp [avg,mul_add,sum_add_distrib]
@[simp] lemma sub (a b : V → ℝ) :
    μ.avg (fun i => a i - b i) = μ.avg a - μ.avg b := by
  simp [avg,mul_sub,sum_sub_distrib]
lemma left (a : V → ℝ) (t : ℝ) :
    μ.avg (fun i => t*a i) = t*μ.avg a := by
  unfold avg; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
lemma right (a : V → ℝ) (t : ℝ) :
    μ.avg (fun i => a i*t) = μ.avg a*t := by
  unfold avg; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

def tri (H : V → V → V → ℝ) := μ.avg fun i => μ.avg fun j => μ.avg fun k => H i j k
lemma rotate (F : V → V → V → ℝ) :
    μ.tri F = μ.tri (fun i j k => F k i j) := by
  unfold tri
  rw [μ.swap (fun i j => μ.avg (F i j))]
  exact congrArg μ.avg (funext fun j => μ.swap (fun i k => F i j k))

lemma rotate' (F : V → V → V → ℝ) :
    μ.tri F = μ.tri (fun i j k => F j k i) := by
  exact (μ.rotate F).trans (μ.rotate (fun i j k => F k i j))
lemma sum3 (F : V → V → V → ℝ) :
    μ.tri (fun i j k => F i j k + F j k i + F k i j) = 3*μ.tri F := by
  have e := μ.rotate F
  have g := μ.rotate' F
  unfold tri at *
  simp only [add]
  linarith

def four (F : V → V → V → V → ℝ) :=
  μ.avg fun i => μ.avg fun j => μ.avg fun k => μ.avg fun l => F i j k l
lemma sum4 (F : V → V → V → V → ℝ) :
    μ.four (fun i j k l => F i j k l + F i j l k + F k l i j + F k l j i)
      = 4*μ.four F := by
  have s (G : V → V → V → V → ℝ) :
      μ.four G = μ.four (fun i j k l => G i j l k) :=
    congrArg μ.avg (funext fun i => congrArg μ.avg (funext fun j => μ.swap (G i j)))
  have t : μ.four F = μ.four (fun i j k l => F k l i j) := by
    unfold four
    rw [show (fun i => μ.avg (fun j => μ.avg (fun k => μ.avg (F i j k)))) =
      (fun i => μ.avg (fun k => μ.avg (fun j => μ.avg (F i j k)))) from
      funext fun i => μ.swap (fun j k => μ.avg (F i j k))]
    rw [μ.swap (fun i k => μ.avg (fun j => μ.avg (F i j k)))]
    exact congrArg μ.avg (funext fun k => μ.rotate' (fun i j l => F i j k l))
  have x := s F
  have z : μ.four (fun i j k l => F k l j i) = μ.four (fun i j k l => F k l i j) :=
    μ.swap (fun i j => μ.avg fun k => μ.avg fun l => F k l j i)
  unfold four at *
  simp only [add]
  linarith

lemma triMono {F G : V → V → V → ℝ} (h : ∀ i j k, F i j k ≤ G i j k) :
    μ.tri F ≤ μ.tri G := μ.mono fun i => μ.mono fun j => μ.mono (h i j)
lemma fourMono {F G : V → V → V → V → ℝ} (h : ∀ i j k l, F i j k l ≤ G i j k l) :
    μ.four F ≤ μ.four G := μ.mono fun i => μ.mono fun j => μ.mono fun k => μ.mono (h i j k)

def edge (q : V → V → ℝ) := μ.avg fun i => μ.avg (q i)
lemma density (H : V → V → V → ℝ) (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (binary : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3) :
    μ.tri H ≤ 2/3 := by
  let d := fun i j => μ.avg (H i j)
  let P := μ.tri H
  let F := fun i j k => H i j k * d i j
  have hn : ∀ i j k, F i j k + F j k i + F k i j ≤ 2*H i j k := by
    intro i j k
    unfold F
    rw [← cyc j k i,← cyc i j k]
    rcases binary i j k with e|e
    · rw [e]; simp
    have b : μ.avg (fun l => H i j l + H j k l + H k i l) ≤ 2 := by
      apply μ.le
      intro l
      have a := free i j k l
      rw [← cyc i k l,← cyc j k l,sym i k l] at a
      linarith only [a,e]
    simp only [add] at b
    unfold d
    rw [e]; linarith
  have h := μ.triMono hn
  rw [sum3] at h
  have t : μ.tri F = μ.avg (fun i => μ.avg fun j => d i j * d i j) := by
    unfold tri F d; simp only [right]
  rw [t] at h
  have v : μ.avg (fun i => μ.avg fun j => 2*P*d i j - P^2) ≤
      μ.avg (fun i => μ.avg fun j => d i j*d i j) := by
    exact μ.mono fun i => μ.mono fun j => by linarith [sq_nonneg (d i j-P)]
  simp only [sub,const,left] at v
  simp only [tri,left] at h
  unfold P tri d at v; unfold d at h; unfold tri
  nlinarith [sq_nonneg (μ.avg (fun i => μ.avg fun j => μ.avg (H i j))-2/3)]

theorem improved (H : V → V → V → ℝ) (Q : V → V → ℝ)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (binary : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3)
    (qs : ∀ i j, Q i j = Q j i) (qp : ∀ i j, 0 ≤ Q i j)
    (qu : ∀ i j, Q i j ≤ 1) (cover : ∀ i j k, H i j k ≤ Q i j + Q j k + Q k i) :
    μ.tri H ≤ 3 * μ.edge Q - 201/200*(μ.edge Q)^2 := by
  let t := fun i => μ.avg (Q i)
  let d := μ.edge Q
  let A := fun k => μ.avg fun i => μ.avg fun j => Q i j * (1-H i j k)
  let D := fun k => d+2*t k-μ.avg (fun i => μ.avg (H k i))
  have d0 : 0 ≤ d := μ.nonneg fun i => μ.nonneg (qp i)
  have d1 : d ≤ 1 := μ.le fun i => μ.le (qu i)
  have hu (i j k) : H i j k ≤ 1 := by rcases binary i j k with e|e <;> linarith
  have A0 (k) : 0 ≤ A k :=
    μ.nonneg fun i => μ.nonneg fun j => mul_nonneg (qp i j) (sub_nonneg.mpr (hu i j k))
  have A1 (k) : A k ≤ d := by
    refine μ.mono fun i => μ.mono fun j => mul_le_of_le_one_right (qp i j) ?_
    rcases binary i j k with e|e <;> linarith
  have D0 (k) : 0 ≤ D k := by
    have e := μ.mono fun i => μ.mono fun j =>
      show H k i j ≤ Q k i + Q i j + Q k j by rw [qs k j]; exact cover k i j
    simp only [add,const] at e
    unfold D d edge t
    linarith only [e]
  have Dsum : μ.avg D = 3*d - μ.tri H := by
    unfold D
    simp only [sub,add,const,left]
    unfold d edge t tri
    ring
  have B : 3*μ.avg A ≤ 3*d-μ.tri H := by
    let F := fun i j k => Q i j*(1-H i j k)
    have g : ∀ i j k, F i j k+F j k i+F k i j ≤ Q i j + Q j k + Q k i - H i j k := by
      intro i j k
      unfold F
      rw [← cyc j k i,← cyc i j k]
      rcases binary i j k with e|e <;> rw [e] <;> linarith [cover i j k]
    have z := μ.triMono g
    rw [μ.sum3 F] at z
    have a : μ.tri F = μ.avg A := μ.rotate' F
    rw [a] at z
    unfold tri at z
    simp only [sub,add,const] at z
    have qs' (k) : μ.avg (fun j => Q j k) = μ.avg (Q k) :=
      congrArg μ.avg (funext fun j => qs j k)
    simp only [qs'] at z
    unfold d edge tri
    linarith only [z]
  have rect : d^2 ≤ 4 * μ.avg (fun k => A k*t k) := by
    let F := fun i j k l => Q i j * (1-H i j k) * Q k l
    have g : ∀ i j k l, Q i j * Q k l ≤
        F i j k l + F i j l k + F k l i j + F k l j i := by
      intro i j k l
      unfold F
      rw [qs l k,qs j i]
      linarith only [mul_le_mul_of_nonneg_right (free i j k l) (mul_nonneg (qp i j) (qp k l))]
    have z := μ.fourMono g
    rw [sum4] at z
    have e : μ.four F = μ.avg (fun k => A k*t k) := by
      unfold four F
      simp only [left]
      have u := μ.rotate' (fun i j k => Q i j*(1-H i j k)*t k)
      unfold tri at u
      unfold t at u
      rw [u]
      unfold A t
      simp only [right]
    rw [e] at z
    unfold four at z
    simp only [left,right] at z
    unfold d edge
    rw [sq]
    exact z
  have pt : ∀ k, 4*(A k*t k) ≤ 2*((1-d)*A k) + 2*(d*D k) := by
    intro k
    have h : μ.avg (fun i => μ.avg (H k i)) ≤ 1 := μ.le fun i => μ.le (hu k i)
    have s : 2*t k ≤ 1-d + D k := by unfold D; linarith
    linarith only [mul_le_mul_of_nonneg_right s (A0 k),mul_le_mul_of_nonneg_right (A1 k) (D0 k)]
  have p := μ.mono pt
  simp only [add,left] at p
  rw [Dsum] at p
  have joint : 3*d^2 ≤ (2+4*d)*(3*d-μ.tri H) := by
    linarith only [p,rect,mul_le_mul_of_nonneg_left B (sub_nonneg.mpr d1)]
  change μ.tri H ≤ 3*d-201/200*d^2
  rcases le_total d (49/200) with h|h
  · have h' : 0 ≤ 3*d-μ.tri H := by rw [← Dsum]; exact μ.nonneg D0
    linarith only [joint,mul_le_mul_of_nonneg_right h h',sq_nonneg d]
  · linarith only [μ.density H cyc sym binary free, h,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr d1)]

theorem fraction (H : V → V → V → ℝ) (Q : V → V → ℝ)
    (cyc : ∀ i j k, H i j k = H j k i)
    (sym : ∀ i j k, H i j k = H j i k)
    (binary : ∀ i j k, H i j k = 0 ∨ H i j k = 1)
    (free : ∀ i j k l, H i j k + H i j l + H k l i + H k l j ≤ 3)
    (qs : ∀ i j, Q i j = Q j i) (qp : ∀ i j, 0 ≤ Q i j)
    (qu : ∀ i j, Q i j ≤ 1) (cover : ∀ i j k, H i j k ≤ Q i j + Q j k + Q k i) :
    μ.tri H ≤ 3 * μ.edge Q - (μ.edge Q)^2 := by
  linarith only [μ.improved H Q cyc sym binary free qs qp qu cover,sq_nonneg (μ.edge Q)]
#print axioms improved
#print axioms density
#print axioms fraction
end Law
end
end Fractional
