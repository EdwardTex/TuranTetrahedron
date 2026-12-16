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
#print axioms localIdentity

/-- r bounds the excess in the degrees of the graph remaining
after removing the predecessors. c is the source error. -/
theorem localCost (q m b e c r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hm : e-b ≤ r) (ho : q*(m-q)-b ≤ r) :
    2/9*(2*q+m-1) ≤ 3*b-e-3*c + 2/3*(q-1/3) +
      (3*(q-1/3)^2 + (m-1/3)^2) + 3*c + 2*r := by
  linarith [localIdentity q m b e, sq_nonneg (2*q+m-1),sq_nonneg (m-q)]

theorem bound (D : V → V → Dir) (H : V → V → V → Bool)
    (hw : ∑ x, w x = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (b e c r : V → ℝ) (hb : ∀ x, 0 ≤ b x) (hr : ∀ x, 0 ≤ r x)
    (roweq : ∀ x, row w D H x = 3*b x - e x - 3*c x)
    (hm : ∀ x, e x-b x ≤ r x)
    (ho : ∀ x, q w D x*(s w D x-q w D x)-b x ≤ r x) :
    tri w (fun x y z => ind (H x y z)) ≤ 5/9 + 3*avg w c + 2*avg w r := by
  have aux (x : V) :
      2/9*((2*q w D x + s w D x)+(-1)) ≤ row w D H x + 2/3*(q w D x + (-1/3)) +
       (3*(q w D x-1/3)^2+(s w D x-1/3)^2) + 3*c x + 2*r x := by
    linarith [localCost _ _ _ _ (c x) _ (hb x) (hr x) (hm x) (ho x), roweq x]
  have h := mono w pos aux
  simp only [add w,scale w,const w hw] at h
  have k := compensation w D H hw pos sym cyc
  simp only [add w,scale w] at k
  linarith [mass w D sym hw]

#print axioms bound
end
end Budget

namespace Budget
open Dir
def oneArrow (a b c : Dir) : Bool :=
  [a,b,c].count blank == 2
def mixed (a b : Dir) : Bool :=
  (a == blank && b == out) || (b == blank && a == out)
def twoBlank (a b : Dir) : Bool := a == blank && b == blank
def source (a b : Dir) : Bool := a == out && b == out
/-- Local events that can remain after all errors vanish.
In particular an inward fork is paid for by a mixed missing pair. -/
theorem tight (a b c : Dir) (h : Bool)
    (eq : 3*ind h + cost a (rev c) h + cost b (rev a) h + cost c (rev b) h = 3)
    (mm : ((twoBlank a (rev c) || twoBlank b (rev a) || twoBlank c (rev b)) && h) = false)
    (oo : ((source a (rev c) || source b (rev a) || source c (rev b)) && h) = false)
    (om : ((mixed a (rev c) || mixed b (rev a) || mixed c (rev b)) && (!h)) = false) :
    oneArrow a b c = false ∧
    h = (decide (2 ≤ 3 - [a,b,c].count blank) &&
      !(source a (rev c) || source b (rev a) || source c (rev b))) := by
  cases h <;> cases a <;> cases b <;> cases c <;>
    first | decide | contradiction |
      simp [source,mixed,twoBlank,rev,cost,gain,o,m,ind,reduceCtorEq] at *
#print axioms tight
end Budget
