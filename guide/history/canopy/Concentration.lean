import Sharp
namespace Concentration
noncomputable section
open Finset Sharp
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
def gainD (a y x : ℝ) := y*x+(a^2-(max (a-x) 0)^2)/2
def budgetD (a y D : ℝ) := D*y^2+y*a^2+a^3/3
lemma nonneg {a y D : ℝ} (ha : 0 ≤ a) (had : a ≤ D) : 0 ≤ budgetD a y D := by
  unfold budgetD
  linarith only [mul_nonneg (sub_nonneg.mpr had) (sq_nonneg y),
    mul_nonneg ha (sq_nonneg (y+a/2)),pow_nonneg ha 3]
lemma move {m a y s : ℝ} (h : m ≤ s) :
    gainD a y s = gainD a y m + gainD (max (a-m) 0) y (s-m) := by
  unfold gainD
  rcases le_total a m with e|e
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_right (by linarith : a-s ≤ 0),
      max_eq_right (by linarith : 0-(s-m) ≤ 0)]
    ring
  rw [max_eq_left (by linarith : 0 ≤ a-m),show a-m-(s-m) = a-s by ring]
  ring
lemma step {a y m Q D : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    4*gainD a y m*Q+4*budgetD (max (a-m) 0) y (D-m) ≤ 4*budgetD a y D+m*Q^2 := by
  unfold gainD budgetD
  rcases le_total m a with e|e
  · rw [max_eq_left (by linarith : 0 ≤ a-m)]
    linarith only [mul_nonneg hm (sq_nonneg (Q-2*y-2*a+m)),pow_nonneg hm 3]
  rw [max_eq_right (by linarith : a-m ≤ 0)]
  linarith only [mul_nonneg ha (sq_nonneg (Q-2*y-a)),
    mul_nonneg (sub_nonneg.mpr e) (sq_nonneg (Q-2*y)),pow_nonneg ha 3]
variable {ι : Type} [DecidableEq ι]
lemma layer (S : Finset ι) (q s : ι → ℝ) (a y D : ℝ)
    (ha : 0 ≤ a) (had : a ≤ D) (hupp : ∀ i ∈ S, s i ≤ D) (hs : ∀ i ∈ S, 0 ≤ s i) :
    4*(∑ i ∈ S, q i * gainD a y (s i)) ≤ energy S q s + 4*budgetD a y D := by
  induction S using Finset.strongInductionOn generalizing s a D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp only [energy, sum_empty,zero_add,mul_zero]
      exact mul_nonneg (by norm_num) (nonneg ha had)
    obtain ⟨j,hj,hl⟩ := S.exists_min_image s hn
    let m := s j
    let u := fun i => s i-m
    let T := S.erase j
    let b := max (a-m) 0
    let z := y
    have hu (i) (hi : i ∈ S) : 0 ≤ u i := sub_nonneg.mpr (hl i hi)
    have hb : 0 ≤ b := le_max_right _ _
    have hU : m ≤ D := hupp j hj
    have hB : b ≤ D-m := max_le (by linarith) (by linarith)
    have H := ih T (Finset.erase_ssubset hj) u b (D-m) hb hB
      (fun i hi => by dsimp [u];linarith [hupp i (mem_of_mem_erase hi)])
      (fun i hi => hu i (mem_of_mem_erase hi))
    have Hq := step (D:=D) (a:=a) (y:=y) (m:=m) (Q:=∑ i ∈ S,q i) ha (hs j hj)
    have zero : u j = 0 := sub_self _
    have small : (∑ i ∈ S, q i * gainD b z (u i)) = ∑ i ∈ T, q i * gainD b z (u i) := by
      exact (sum_erase (f:=fun i => q i * gainD b z (u i)) (s:=S)
        (a:=j) (by simp [zero,gainD,max_eq_left hb])).symm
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
    have gg : (∑ i ∈ S,q i*gainD a y (s i)) =
        gainD a y m*(∑ i ∈ S,q i) + ∑ i ∈ T,q i*gainD b z (u i) := by
      rw [← small, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [move (y:=y) (a:=a) (hl i hi)]
      change q i*(gainD a y m+gainD b z (u i)) = _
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
    change 4*gainD a y m*(∑ i ∈ S,q i)+4*budgetD b z (D-m) ≤ _ at Hq
    linarith

lemma mean {m d t p h : ℝ} (ht : d ≤ t) (hm : 0 ≤ m)
    (hh : d*t+2*h ≤ t^2) (hp : 0 ≤ p) (k : m^2-d*m ≤ p+2*h) :
    m^2-t*m ≤ p := by
  rcases le_total t m with x|x
  · linarith only [hh,k,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr x)]
  linarith only [hp,mul_le_mul_of_nonneg_left x hm]
lemma localBound {s a m p : ℝ} (hs : 0 ≤ s)
    (hp : 0 ≤ p) (h : m^2-2*a*m ≤ p) :
    2*s*m ≤ s^2+p+2*gainD a a s := by
  unfold gainD
  rcases le_total a s with x|x
  · rw [max_eq_right (by linarith : a-s ≤ 0)]
    linarith only [h,sq_nonneg (s+a-m)]
  rw [max_eq_left (by linarith : 0 ≤ a-s)]
  rcases le_total m (2*a) with y|y
  · linarith only [hp,mul_le_mul_of_nonneg_left y hs]
  linarith only [h,mul_le_mul_of_nonneg_right (show 2*s ≤ m by linarith)
    (sub_nonneg.mpr y)]
#print axioms layer
#print axioms mean
#print axioms localBound
end
end Concentration
