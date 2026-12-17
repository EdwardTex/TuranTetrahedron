import Base
import Mathlib.Data.Real.Sqrt
namespace Shuttle
noncomputable section
open Finset Cloth
open scoped Classical
def z (p : Prop) : ℝ := if p then 1 else 0
@[simp] lemma z_yes {p : Prop} (h : p) : z p = 1 := by simp [z,h]
@[simp] lemma z_no {p : Prop} (h : ¬p) : z p = 0 := by simp [z,h]
lemma zn (p : Prop) : 0 ≤ z p := by unfold z; split <;> norm_num
lemma zu (p : Prop) : z p ≤ 1 := by unfold z; split <;> norm_num
lemma zz (p : Prop) : (z p)^2=z p := by unfold z; split <;> norm_num
variable {V Y : Type} [Fintype V] [Fintype Y]
def av (m : Mass V) (f : V → ℝ) := ∑ i, m.w i*f i
theorem mono (m : Mass V) {f g : V → ℝ} (h : ∀ i, f i ≤ g i) : av m f ≤ av m g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (m.pos i).le
theorem mon2 (m : Mass V) (n : Mass Y) {f g : V → Y → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    av m (fun i => av n (f i)) ≤ av m (fun i => av n (g i)) :=
  mono m fun i => mono n (h i)
lemma pos (m : Mass V) {f : V → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av m f :=
  sum_nonneg fun i _ => mul_nonneg (m.pos i).le (h i)
lemma cong (m : Mass V) {f g : V → ℝ} (h : ∀ i, f i = g i) : av m f = av m g :=
  congrArg (av m) (funext h)
lemma plus (m : Mass V) (f g : V → ℝ) : av m (fun i => f i+g i) = av m f+av m g := by
  simp only [av,mul_add,sum_add_distrib]
lemma minus (m : Mass V) (f g : V → ℝ) : av m (fun i => f i-g i) = av m f-av m g := by
  simp only [av,mul_sub,sum_sub_distrib]
lemma const (m : Mass V) (a : ℝ) : av m (fun _ => a)=a := by
  unfold av
  rw [←sum_mul,m.total,one_mul]
lemma left (m : Mass V) (a : ℝ) (f : V → ℝ) : av m (fun i => a*f i)=a*av m f := by
  unfold av
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring
lemma right (m : Mass V) (f : V → ℝ) (a : ℝ) : av m (fun i => f i*a)=av m f*a := by
  simp only [av,sum_mul,mul_assoc]
lemma flip (m : Mass V) (n : Mass Y) (f : V → Y → ℝ) :
    av m (fun i => av n (f i)) = av n (fun j => av m fun i => f i j) := by
  simp only [av,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring
lemma bound (m : Mass V) {f : V → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : av m f ≤ a :=
  (mono m h).trans_eq (const m a)
lemma square (m : Mass V) (f : V → ℝ) :
    (av m f)^2 ≤ av m fun i => (f i)^2 := by
  have h := pos m (fun i => sq_nonneg (f i-av m f))
  have w : av m (fun i => (f i-av m f)^2) =
      av m (fun i => f i^2 - 2*av m f*f i + (av m f)^2) := by
    apply cong
    intro i
    ring
  rw [w,plus,minus,left,const] at h
  linarith
lemma prod (m : Mass V) (n : Mass Y) (f : V → ℝ) (g : Y → ℝ) :
    av m (fun i => av n (fun j => f i*g j)) = av m f*av n g := by
  simp only [left,right]
lemma mark (m : Mass V) (p : V → Prop) : av m (fun i => z (p i)) = m.vol p := by
  simp [av,Mass.vol,z,mul_ite]
lemma convSq (m : Mass V) (n : Mass Y) (f : Y → V → ℝ) :
    av n (fun j => av n fun k => av m (fun i => f j i * f k i)) =
    av m (fun i => (av n fun j => f j i)^2) := by
  calc
    _ = av n (fun j => av m (fun i => av n fun k => f j i * f k i)) := by
      apply cong; intro j; exact flip n m _
    _ = _ := by
      rw [flip n m]
      simp only [left,right,pow_two]
