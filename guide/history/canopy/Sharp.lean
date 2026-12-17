import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace Sharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

def gain (a y x : ℝ) := y*x - (max (x-a) 0)^2/2
def budget (a y : ℝ) := a*(max y 0)^2 + (max y 0)^3/3
lemma translate {m a y s : ℝ} (h : m ≤ s) :
    gain a y s = gain a y m + gain (max (a-m) 0) (y-max (m-a) 0) (s-m) := by
  unfold gain
  rcases le_total a m with hm|hm
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_left (by linarith : 0 ≤ m-a),
      max_eq_left (by linarith : 0 ≤ s-a),max_eq_left (by linarith : 0 ≤ s-m-0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_right (by linarith : m-a ≤ 0),
      show s-m-(a-m) = s-a by ring]
    ring
lemma step {a y m Q : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hq : 0 ≤ Q) :
    4*gain a y m*Q+4*budget (max (a-m) 0) (y-max (m-a) 0) ≤ 4*budget a y + m*Q^2 := by
  unfold gain budget
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, max_eq_right (show y-max (m-a) 0 ≤ 0 by
      linarith [le_max_right (m-a) (0:ℝ)])]
    have hu : y*m-(max (m-a) 0)^2/2 ≤ 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg h hm, sq_nonneg (max (m-a) 0)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hu hq,mul_nonneg hm (sq_nonneg Q)]
  rw [max_eq_left h]
  rcases le_total m a with g | g
  · rw [max_eq_right (by linarith : m-a ≤ 0),max_eq_left (by linarith : 0 ≤ a-m),
      sub_zero,max_eq_left h]
    linarith [mul_nonneg hm (sq_nonneg (Q-2*y))]
  rw [max_eq_left (by linarith : 0 ≤ m-a),max_eq_right (by linarith : a-m ≤ 0)]
  have hc := mul_nonneg ha (sq_nonneg (Q-2*y))
  rcases le_total 0 (y-(m-a)) with h'|h'
  · rw [max_eq_left h']
    have hv : 0 ≤ m-a := by linarith
    linarith [mul_nonneg hv (sq_nonneg (Q-2*y+(m-a))), show 0 ≤ (m-a)^3 by positivity]
  · rw [max_eq_right h']
    linarith [mul_nonneg h (sq_nonneg (Q-y)),show 0 ≤ y^3 by positivity,
      mul_nonneg (show 0 ≤ m-a-y by linarith) (sq_nonneg Q),mul_nonneg (sq_nonneg (m-a-y)) hq]

variable {ι : Type} [DecidableEq ι]
def energy (S : Finset ι) (q s : ι → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, q i*q j*min (s i) (s j)

lemma lower (S : Finset ι) (q s : ι → ℝ) (a y : ℝ)
    (ha : 0 ≤ a) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i ∈ S, 0 ≤ s i) :
    4*(∑ i ∈ S, q i * gain a y (s i)) ≤ energy S q s + 4*budget a y := by
  induction S using Finset.strongInductionOn generalizing s a y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp only [energy, sum_empty,zero_add,mul_zero]
      unfold budget
      have h : 0 ≤ max y 0 := le_max_right _ _
      positivity
    obtain ⟨j,hj,hl⟩ := S.exists_min_image s hn
    let m := s j
    let u := fun i => s i-m
    let T := S.erase j
    let b := max (a-m) 0
    let z := y-max (m-a) 0
    have hu (i) (hi : i ∈ S) : 0 ≤ u i := sub_nonneg.mpr (hl i hi)
    have hb : 0 ≤ b := le_max_right _ _
    have H := ih T (Finset.erase_ssubset hj) u b z hb (fun i hi => hu i (mem_of_mem_erase hi))
    have Hq := step (a:=a) (y:=y) (m:=m) (Q:=∑ i ∈ S,q i) ha (hs j hj)
        (sum_nonneg (fun i _ => hq i))
    have zero : u j = 0 := sub_self _
    have small : (∑ i ∈ S, q i * gain b z (u i)) = ∑ i ∈ T, q i * gain b z (u i) := by
      exact (sum_erase (f:=fun i => q i * gain b z (u i)) (s:=S)
        (a:=j) (by simp [hb,zero,gain,max_eq_right (by linarith : 0-b ≤ 0)])).symm
    have ee : energy S q u = energy T q u := by
      unfold energy
      rw [← sum_erase (s:=S) (a:=j) (by
        apply sum_eq_zero
        intro i hi
        simp [zero,min_eq_left (hu i hi)])]
      apply sum_congr rfl
      intro i hi
      symm
      apply sum_erase
      simp [zero,min_eq_right (hu i (mem_of_mem_erase hi))]
    have gg : (∑ i ∈ S,q i*gain a y (s i)) =
        gain a y m*(∑ i ∈ S,q i) + ∑ i ∈ T,q i*gain b z (u i) := by
      rw [← small, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [translate (y:=y) (a:=a) (hl i hi)]
      change q i*(gain a y m+gain b z (u i)) = _
      ring
    have rr : energy S q s = energy T q u + m*(∑ i ∈ S,q i)^2 := by
      rw [←ee, sq, sum_mul, mul_sum]
      unfold energy
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have hh : min (s i) (s k) = min (u i) (u k) + m := by
        dsimp [u]
        rcases le_total (s i) (s k) with p|p
        · rw [min_eq_left p,min_eq_left (by linarith : s i-m ≤ s k-m)]
          ring
        · rw [min_eq_right p,min_eq_right (by linarith : s k-m ≤ s i-m)]
          ring
      rw [hh]; ring
    rw [gg,rr]
    change 4*gain a y m*(∑ i ∈ S,q i)+4*budget b z ≤ _ at Hq
    linarith

lemma mainCase {s a m pi pj : ℝ} (h : m^2 ≤ pi+pj) (ha : m ≤ a) :
    2*s*m+(max (s-a) 0)^2 ≤ s^2+pi+pj := by
  rcases le_total s a with h'|h'
  · rw [max_eq_right (by linarith : s-a ≤ 0)]
    linarith [sq_nonneg (s-m)]
  · rw [max_eq_left (by linarith : 0 ≤ s-a)]
    nlinarith [mul_nonneg (show 0 ≤ a-m by linarith) (show 0 ≤ 2*s-a-m by linarith)]

theorem mainEstimate (S : Finset ι) (q s : ι → ℝ) (a y C : ℝ)
    (ha : 0 ≤ a) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i ∈ S, 0 ≤ s i)
    (h : energy S q s + 2*(∑ i ∈ S, q i*(max (s i-a) 0)^2) ≤ 4*C) :
    y*(∑ i ∈ S, q i*s i) ≤ C+budget a y := by
  have hh := lower S q s a y ha hq hs
  have he : 4*(∑ i ∈ S, q i*gain a y (s i)) =
      4*y*(∑ i ∈ S, q i*s i) - 2*(∑ i ∈ S, q i*(max (s i-a) 0)^2) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold gain
    ring
  linarith

theorem sharp (S : Finset ι) (q s : ι → ℝ) (u C : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i ∈ S, 0 ≤ s i)
    (hu : 0 ≤ u) (mass : u^2 = ∑ i ∈ S, q i*s i)
    (h : energy S q s + 2*(∑ i ∈ S, q i*(s i)^2) ≤ 4*C) :
    2*u^3 ≤ 3*C := by
  have h' : energy S q s + 2*(∑ i ∈ S, q i*(max (s i-0) 0)^2) ≤ 4*C := by
    convert h using 3
    apply sum_congr rfl
    intro i hi
    rw [sub_zero,max_eq_left (hs i hi)]
  have t := mainEstimate S q s 0 u C le_rfl hq hs h'
  unfold budget at t
  rw [max_eq_left hu,←mass] at t
  linarith
#print axioms lower
#print axioms mainCase
#print axioms mainEstimate
#print axioms sharp
end
end Sharp
namespace Sharp
theorem profileCase {a t d h C q p b e : ℝ}
    (hk : h ≤ a*q) (hq : 0 ≤ q)
    (hh : h-t*q ≤ 1/3*(max (a-t) 0)^3)
    (hr : (t-a)*d ≤ C+budget a (t-a))
    (he : 0 ≤ e)
    (hd : a^3-h+a*(d+e)+C+b-t*(a^2-q+d+e) ≤ p) :
    (a^3-t^3)/3 + (max (a-t) 0)^3/3 + t*(max (a-t) 0)^2 + b ≤ p+(max (t-a) 0)*e := by
  unfold budget at hr
  rcases le_total t a with h₁|h₁
  · rw [max_eq_right (by linarith : t-a ≤ 0)] at hr ⊢
    rw [max_eq_left (by linarith : 0 ≤ a-t)] at hh ⊢
    linarith [mul_nonneg (sub_nonneg.mpr h₁) he]
  · rw [max_eq_left (by linarith : 0 ≤ t-a)] at hr ⊢
    rw [max_eq_right (by linarith : a-t ≤ 0)]
    linarith [mul_le_mul_of_nonneg_right h₁ hq]
#print axioms profileCase
end Sharp
namespace Sharp
lemma optimize {x u : ℝ} (hu : 0 ≤ u) : x*u^2-2/3*u^3 ≤ (max x 0)^3/3 := by
  have hm : 0 ≤ max x 0 := le_max_right _ _
  linarith [mul_nonneg (sq_nonneg (u-max x 0)) (show 0 ≤ 2*u+max x 0 by linarith),
    mul_le_mul_of_nonneg_right (le_max_left x 0) (sq_nonneg u)]

lemma cyclic {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z) :
    y*(x-y)^2 + z*(y-z)^2 ≤ z*(x-z)^2+(x-z)^3/3 := by
  have h : 0 ≤ x-y := by linarith
  have k : 0 ≤ y-z := by linarith
  linarith [show 0 ≤ (x-y)^3 by positivity,show 0 ≤ (y-z)^3 by positivity,
    mul_nonneg (mul_nonneg hz h) k,mul_nonneg h (sq_nonneg (y-z))]
lemma absorb {y D L a : ℝ} (ha : 0 < a) (h : D^2 ≤ 4*a*L) :
    y*D-L ≤ a*y^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith [sq_nonneg (2*a*y-D)]
#print axioms optimize
#print axioms cyclic
#print axioms absorb
end Sharp
