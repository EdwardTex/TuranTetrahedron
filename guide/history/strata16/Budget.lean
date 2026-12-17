import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Budget
open Finset
noncomputable section
set_option maxHeartbeats 1600000
inductive Dir | out | blank | inn deriving DecidableEq
open Dir
def rev : Dir → Dir | out => inn | blank => blank | inn => out
def o (a : Dir) : ℝ := if a = out then 1 else 0
def m (a : Dir) : ℝ := if a = blank then 1 else 0
def ind (h : Bool) : ℝ := if h then 1 else 0
def gain (a b : Dir) (h : Bool) : ℝ :=
  3/2*(o a*m b + m a*o b)*(1-ind h) - m a*m b*ind h - 3*o a*o b*ind h
def cost (a b : Dir) (h : Bool) : ℝ :=
  3*o a*o b + m a*m b + gain a b h
lemma count (a b c : Dir) (h : Bool)
 :
  3*ind h + cost a (rev c) h + cost b (rev a) h + cost c (rev b) h ≤ 3 := by
  cases h <;> cases a <;> cases b <;> cases c <;>
    simp [cost,gain,o,m,rev,ind,reduceCtorEq] at * <;> norm_num
variable {V : Type} [Fintype V]
def avg (w f : V → ℝ) := ∑ x, w x * f x
variable (w : V → ℝ)
lemma add (f g : V → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]
lemma scale (a : ℝ) (f : V → ℝ) :
    avg w (fun i => a * f i) = a * avg w f := by
  simp only [avg,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring
lemma const (hw : ∑ x, w x = 1) (a : ℝ) : avg w (fun _ => a) = a := by
  rw [avg, ← sum_mul, hw, one_mul]
lemma mono (hw : ∀ i, 0 ≤ w i) {f g : V → ℝ} (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
lemma swap (f : V → V → ℝ) :
    avg w (fun x => avg w (f x)) = avg w (fun y => avg w fun x => f x y) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def tri (F : V → V → V → ℝ) :=
  avg w fun x => avg w fun y => avg w fun z => F x y z
lemma rotate (F : V → V → V → ℝ) :
    tri w (fun x y z => F y z x) = tri w F := by
  unfold tri
  rw [swap w (fun x y => avg w fun z => F y z x)]
  simp only [swap w (fun z x => F _ z x)]
def row (D : V → V → Dir) (H : V → V → V → Bool) (x : V) :=
  avg w fun y => avg w fun z => gain (D x y) (D x z) (H x y z)
def q (D : V → V → Dir) (x : V) := avg w fun y => o (D x y)
def s (D : V → V → Dir) (x : V) := avg w fun y => m (D x y)
lemma productAvg (f : V → ℝ) (a : ℝ) :
    avg w (fun y => avg w fun z => a*f y*f z) = a*(avg w f)^2 := by
  simp only [scale w]
  simp_rw [show ∀ y, a*f y*avg w f = (a*avg w f)*f y from fun y => by ring]
  rw [scale]; ring
lemma rowcost (D : V → V → Dir) (H : V → V → V → Bool) (x : V) :
    avg w (fun y => avg w fun z => cost (D x y) (D x z) (H x y z)) =
      3*q w D x ^2 + s w D x ^2 + row w D H x := by
  simp only [cost,add w]
  have h := productAvg w (fun i => m (D x i)) 1
  simp only [one_mul] at h
  rw [productAvg w (fun i => o (D x i)) 3,h]; rfl
lemma mass (D : V → V → Dir) (sym : ∀ x y, D y x = rev (D x y))
    (hw : ∑ x, w x = 1) : avg w (s w D) + 2*avg w (q w D) = 1 := by
  have aux : ∀ x y, (m (D x y) + o (D x y)) + o (D y x) = 1 := by
    intro x y; rw [sym x y]; cases D x y <;> simp [m,o,rev,reduceCtorEq]
  have B : avg w (fun x => avg w fun y =>
      (m (D x y) + o (D x y)) + o (D y x)) = 1 := by simp_rw [aux,const w hw]
  simp only [add w] at B
  rw [swap w (fun i j => o (D j i))] at B
  unfold s q; linarith
theorem compensation (D : V → V → Dir) (H : V → V → V → Bool)
    (hw : ∑ x, w x = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    :
    tri w (fun x y z => ind (H x y z)) + avg w (row w D H) +
      2/3*(avg w (q w D) - 1/3) +
      avg w (fun x => 3*(q w D x - 1/3)^2 + (s w D x - 1/3)^2) ≤ 5/9 := by
  let F := fun x y z => cost (D x y) (D x z) (H x y z)
  have A : ∀ x y z, 3*ind (H x y z) + F x y z + F y z x + F z x y ≤ 3 := by
    intro x y z
    have t := count (D x y) (D y z) (D z x) (H x y z)
    rw [←sym,←sym,←sym] at t
    have c := cyc x y z
    have d := c.trans (cyc y z x)
    unfold F
    rw [←c,←d]
    exact t
  have B : tri w (fun x y z => 3*ind (H x y z) + F x y z + F y z x + F z x y) ≤
      tri w (fun _ _ _ => 3) :=
    mono w pos fun x => mono w pos fun y => mono w pos fun z => A x y z
  have rot := rotate w F
  have rot2 := rotate w (fun x y z => F y z x)
  unfold tri at B rot rot2 ⊢
  simp only [add w,scale w,const w hw] at B
  rw [rot2,rot] at B
  have T : ∀ x, avg w (fun y => avg w fun z => F x y z) =
      (3*(q w D x - 1/3)^2 + (s w D x - 1/3)^2) + 2*q w D x +
      2/3*s w D x + (-4/9) + row w D H x := by
    intro x; unfold F; rw [rowcost]; ring
  simp_rw [T] at B
  simp only [add w,scale w,const w hw] at B
  simp only [add w,scale w]
  linarith [mass w D sym hw]
#print axioms compensation
lemma localIdentity (a t b e : ℝ) :
    (3*b-e) + 2/3*(a-1/3) + (3*(a-1/3)^2 + (t-1/3)^2)
     = 2/9*(2*a+t-1) + 4/9*(2*a+t-1)^2 + 5/9*(t-a)^2 +
       4/3*b - (e-b) - 2/3*(a*(t-a)-b) := by ring
theorem criterion (D : V → V → Dir) (H : V → V → V → Bool)
    (hw : ∑ x, w x = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (ε : ℝ) (bound : -ε ≤ avg w (row w D H) + 2/3*(avg w (q w D) - 1/3)) :
    tri w (fun x y z => ind (H x y z)) ≤ 5/9 + ε := by
  have sq : 0 ≤ avg w (fun x => 3*(q w D x - 1/3)^2 + (s w D x - 1/3)^2) := by
    apply sum_nonneg; intro x _
    exact mul_nonneg (pos x) (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  linarith [compensation w D H hw pos sym cyc]
#print axioms localIdentity
#print axioms criterion
lemma oneSide (q m b e : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    (hs : q*(m-q) ≤ b) (hm : 4*m ≤ 7*q)
    (he : e*q^2 ≤ 2*m*b*q-b^2) :
    0 ≤ 3*b-e-2/3*q*(m-q)+5/9*(m-q)^2 := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hq)
  by_cases h : m ≤ q
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hb hq.le),
      mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hq.le 3),
      mul_nonneg hb (sq_nonneg q), sq_nonneg ((m-q)*q)]
  · have u := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hm)
    nlinarith [mul_nonneg u (sq_nonneg q),sq_nonneg (b-q*(m-q)),
      mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg q)]
#print axioms oneSide
end
end Budget
