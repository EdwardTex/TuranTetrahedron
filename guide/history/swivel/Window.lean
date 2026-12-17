import Base
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FunProp
namespace Swivel
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} (μ : Fin n → ℝ)
def wt (j : ℕ) := if h : j < n then μ ⟨j,h⟩ else 0
def cut (j : ℕ) := ∑ k ∈ range j, wt μ k
def clip (t : ℝ) (j : ℕ) := min t (cut μ j)
def leftPart (t : ℝ) (i : Fin n) := clip μ t (i.val+1)-clip μ t i.val
def win (t : ℝ) (i : Fin n) := leftPart μ (t+1/2) i - leftPart μ t i
def inside (t : ℝ) (i : Fin n) := cut μ i.val < t ∧ t < cut μ (i.val+1)
theorem step (i : Fin n) : cut μ (i.val+1) = cut μ i.val+μ i := by
  simp [cut, sum_range_succ,wt,i.isLt]
theorem last (h : ∑ i, μ i = 1) : cut μ n = 1 := by
  unfold cut
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [wt,dif_pos (Fin.isLt _),Fin.eta] using h
lemma first : cut μ 0 = 0 := by simp [cut]
lemma increasing (h : ∀ i, 0 < μ i) : Monotone (cut μ) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold cut
  rw [sum_range_succ]
  apply le_add_of_nonneg_right
  unfold wt; split
  · exact (h _).le
  · exact le_rfl
theorem contWin : Continuous (win μ) := by
  apply continuous_pi
  intro i
  unfold win leftPart clip
  fun_prop
theorem massLeft (h : ∑ i, μ i = 1) {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1) :
    ∑ i, leftPart μ t i = t := by
  unfold leftPart
  rw [Fin.sum_univ_eq_sum_range (fun j => clip μ t (j+1) - clip μ t j),sum_range_sub]
  simp only [clip,first,last μ h,min_eq_left r,min_eq_right l,sub_zero]
theorem massWin (h : ∑ i, μ i = 1) {t : ℝ} (l : 0 ≤ t) (r : t ≤ 1/2) :
    ∑ i, win μ t i = 1/2 := by
  unfold win
  rw [sum_sub_distrib,massLeft μ h (by linarith : 0 ≤ t+1/2) (by linarith),
    massLeft μ h l (by linarith)]
  ring
lemma flipWin (h : ∑ i, μ i = 1) (p : ∀ i, 0 < μ i) (i : Fin n) :
    win μ (1/2) i = μ i - win μ 0 i := by
  have lo := increasing μ p (Nat.zero_le i.val)
  have hi := increasing μ p (show i.val+1 ≤ n from i.isLt)
  rw [first] at lo
  rw [last μ h] at hi
  have t := step μ i
  unfold win leftPart clip
  have f : (1:ℝ)/2+1/2=1 := by norm_num
  rw [f,zero_add,min_eq_right hi,min_eq_right (show cut μ i.val ≤ 1 by linarith [p i]),
    min_eq_left (show 0 ≤ cut μ (i.val+1) by linarith [p i]),min_eq_left lo]
  linarith
lemma clipper {a b u : ℝ} (e : a ≤ b) :
    0 ≤ min u b - min u a ∧ min u b - min u a ≤ b-a := by
  simp only [min_def]
  split_ifs <;> constructor <;> linarith
lemma winBounds (h : ∀ i, 0 < μ i) (t : ℝ) (i : Fin n) :
    0 ≤ win μ t i ∧ win μ t i ≤ μ i := by
  have g := h i
  have e := step μ i
  have b := clipper (u:=t+1/2) (show cut μ i.val ≤ cut μ (i.val+1) by linarith)
  have a := clipper (u:=t) (show cut μ i.val ≤ cut μ (i.val+1) by linarith)
  unfold win leftPart clip
  constructor
  · simp only [min_def]
    split_ifs <;> linarith
  · linarith
lemma oneCut (p : ∀ i, 0 < μ i) (t : ℝ) {i j : Fin n}
    (a : inside μ t i) (b : inside μ t j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt.mpr (increasing μ p (show i.val+1 ≤ j.val from h))) (b.1.trans a.2))
  · exact h
  · exact False.elim ((not_lt.mpr (increasing μ p (show j.val+1 ≤ i.val from h))) (a.1.trans b.2))
lemma noCut (t : ℝ) (i : Fin n) (p : 0 < μ i) (u : ¬inside μ t i) :
    leftPart μ t i = 0 ∨ leftPart μ t i = μ i := by
  have e := step μ i
  unfold inside at u
  unfold leftPart clip
  rcases le_or_gt t (cut μ i.val) with l|l
  · left; rw [min_eq_left (show t ≤ cut μ (i.val+1) by linarith),min_eq_left l];ring
  · have a := le_of_not_gt (fun r => u ⟨l,r⟩)
    right; rw [min_eq_right a,min_eq_right l.le]; linarith
theorem few (p : ∀ i, 0 < μ i) (t : ℝ) (i : Fin n)
    (l : 0 < win μ t i) (r : win μ t i < μ i) :
    inside μ t i ∨ inside μ (t+1/2) i := by
  by_contra! hh
  unfold win at l r
  rcases noCut μ t i (p i) hh.1 with a|a <;>
    rcases noCut μ (t+1/2) i (p i) hh.2 with b|b <;> linarith
theorem balanced (h : ∑ i, μ i = 1) (p : ∀ i, 0 < μ i)
    (F : (Fin n → ℝ) → ℝ) (fc : Continuous F) :
    ∃ t ∈ Set.Icc (0:ℝ) (1/2), F (win μ t) = F (fun i => μ i-win μ t i) := by
  let f := fun t => F (win μ t) - F (fun i => μ i-win μ t i)
  have cont : Continuous f := by
    apply Continuous.sub (fc.comp (contWin μ))
    apply fc.comp
    apply continuous_pi
    intro i; exact continuous_const.sub ((continuous_apply i).comp (contWin μ))
  have a : win μ (1/2) = fun i => μ i-win μ 0 i := funext (flipWin μ h p)
  have e : f (1/2) = -f 0 := by
    unfold f
    rw [a]
    simp
  have g : (0:ℝ) ∈ f '' Set.Icc (0:ℝ) (1/2) := by
    rcases le_total (f 0) 0 with l|l
    · apply intermediate_value_Icc (by norm_num) cont.continuousOn
      exact ⟨l, e.symm ▸ (neg_nonneg.mpr l : 0 ≤ -f 0)⟩
    · apply intermediate_value_Icc' (by norm_num) cont.continuousOn
      exact ⟨e.symm ▸ (neg_nonpos.mpr l : -f 0 ≤ 0),l⟩
  obtain ⟨t,b,c⟩ := g
  exact ⟨t,b,sub_eq_zero.mp c⟩
#print axioms balanced
