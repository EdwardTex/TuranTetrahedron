import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Interlock
set_option maxHeartbeats 1800000
noncomputable section
theorem inc {t s r : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (he : r^2 = t^2+s^2) :
    2*r^3/3 + s^3/36 ≤ 2*t^3/3 + 2*s^3/3 + s^2*(t-5*s/12) := by
  have e : (r^3)^2 = (t^2+s^2)^3 := by rw [← he]; ring
  have hn : 0 ≤ t := hs.trans ht
  have hd := sub_nonneg.mpr ht
  have h : 0 ≤ 2*t^3/3-3*t^2*s/4+t*s^2-8*s^3/9 := by
    linarith only [show 0 ≤ (t-s)^3 by positivity, show 0 ≤ (t-s)^2*s by positivity,
      show 0 ≤ (t-s)*s^2 by positivity, show 0 ≤ s^3 by positivity]
  have hh : (r^3)^2 ≤ (t^3+3*t*s^2/2+s^3/3)^2 := by
    linarith only [e,mul_nonneg (show 0 ≤ s^3 by positivity) h]
  have hv : r^3 ≤ t^3+3*t*s^2/2+s^3/3 := le_of_sq_le_sq hh (by positivity)
  linarith only [hv]

def squares : List ℝ → ℝ
  | [] => 0
  | s::xs => s^2 + squares xs
def rest : List ℝ → ℝ
  | [] => 0
  | s::xs => (if xs = [] then 0 else s^3) + rest xs
def fee (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | s::xs => s-5*a/12 + fee a xs
def cost : List ℝ → ℝ
  | [] => 0
  | s::xs => 2*s^3/3 + s^2*fee s xs + cost xs

lemma root {v : ℝ} (h : 0 ≤ v) : ∃ r : ℝ, 0 ≤ r ∧ r^2 = v := by
  have hf : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  have hx := intermediate_value_Icc (show (0:ℝ) ≤ v+1 by linarith) hf.continuousOn
  obtain ⟨r,hr,he⟩ := hx (show v ∈ Set.Icc ((0:ℝ)^2) ((v+1)^2) from ⟨by nlinarith,by nlinarith⟩)
  exact ⟨r,hr.1,he⟩

lemma lower (xs : List ℝ) {s : ℝ} (hs : 0 ≤ s)
    (he : xs ≠ []) (hb : ∀ t ∈ xs, s ≤ t) :
    ∃ r : ℝ, s ≤ r ∧ r^2 = squares xs ∧ r - 5*s/12 ≤ fee s xs := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    have ht := hb t (by simp)
    have hn := hs.trans ht
    by_cases hx : xs = []
    · subst xs
      exact ⟨t,ht,by simp [squares],by simp [fee]⟩
    obtain ⟨u,hu,hu2,hf⟩ := ih hx (fun y hy => hb y (by simp [hy]))
    obtain ⟨r,hr0,hr⟩ := root (show 0 ≤ t^2+u^2 by positivity)
    have htr : t ≤ r := le_of_sq_le_sq (by nlinarith) hr0
    refine ⟨r,ht.trans htr,by rw [squares,← hu2,hr],?_⟩
    have hru : r ≤ t+u-5*s/12 := by
      apply le_of_sq_le_sq _ (by linarith)
      linarith only [hr,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu),
        mul_nonneg (sub_nonneg.mpr ht) hs, mul_nonneg (sub_nonneg.mpr hu) hs,
        sq_nonneg s]
    rw [fee]; linarith

theorem many (xs : List ℝ) (hn : ∀ s ∈ xs, 0 ≤ s)
    (ho : xs.Pairwise (· ≤ ·)) {r : ℝ} (hr : 0 ≤ r) (he : r^2 = squares xs) :
    2*r^3/3 + rest xs/36 ≤ cost xs := by
  induction xs generalizing r with
  | nil =>
    simp only [squares] at he
    have : r = 0 := by nlinarith
    simp [this,cost,rest]
  | cons s xs ih =>
    have hs := hn s (by simp)
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
    by_cases hx : xs = []
    · subst xs
      simp only [squares,add_zero] at he
      have heq := le_of_sq_le_sq he.le hs
      simp only [cost,rest,fee,ite_true,mul_zero,add_zero,zero_div]
      linarith [pow_le_pow_left₀ hr heq 3]
    obtain ⟨t,hle,ht2,hf⟩ := lower xs hs hx hl
    have hi := ih (fun y hy => hn y (by simp [hy])) ht (hs.trans hle) ht2
    have hj := inc hs hle (by rw [he,ht2,squares,add_comm])
    rw [cost,rest,if_neg hx]
    linarith [mul_le_mul_of_nonneg_left hf (sq_nonneg s)]

theorem bound (xs : List ℝ) (hn : ∀ s ∈ xs, 0 ≤ s)
    (ho : xs.Pairwise (· ≤ ·)) {r : ℝ} (hr : 0 ≤ r) (he : r^2 = squares xs)
    (l : ℝ) :
    l-l^2 + (1-l)*squares xs - cost xs +
      l^3/3 + rest xs/36 + (1-l-r)^2*(1-l+2*r)/3 ≤ 1/3 := by
  rw [← he]
  linarith only [many xs hn ho hr he]
theorem oneColor (xs : List ℝ) (hn : ∀ s ∈ xs, 0 ≤ s)
    (ho : xs.Pairwise (· ≤ ·)) {r : ℝ} (hr : 0 ≤ r) (he : r^2 = squares xs)
    (C : ℝ) :
    C*squares xs - cost xs + rest xs/36 + (C-r)^2*(C+2*r)/3 ≤ C^3/3 := by
  rw [← he]
  linarith only [many xs hn ho hr he]
end
end Interlock
#print axioms Interlock.bound
#print axioms Interlock.oneColor
