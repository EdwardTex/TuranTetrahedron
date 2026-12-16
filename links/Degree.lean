import Counts

namespace LinkCounts
open Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Type} [Fintype X]
def deg (w : X → ℝ) (G : X → X → ℝ) (x : X) := E w (G x)
def tri (w : X → ℝ) (G : X → X → ℝ) :=
  E w fun x => E w fun y => E w fun z => G x y * G x z * G y z

lemma product (w f : X → ℝ) :
    (E w fun i => E w fun j => f i * f j) = (E w f)^2 := by
  simp only [E,sq,sum_mul,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma factor (w f : X → ℝ) : (E w fun i => f i * E w f) = (E w f)^2 := by
  simp only [E,sq,sum_mul,mul_assoc]

lemma variance (w f : X → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (E w f)^2 ≤ (∑ i, w i) * E w (fun i => (f i)^2) := by
  have h := mono w hw fun i => mono w hw fun j =>
    (show 2*(f i*f j) ≤ (f i)^2 + (f j)^2 by linarith [sq_nonneg (f i-f j)])
  simp only [times,add,const,product] at h
  rw [factor w f] at h
  linarith

/-- The measure on the remainder is not normalized. -/
theorem mantel (w : X → ℝ) (G : X → X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sym : ∀ i j, G i j = G j i) (lo : ∀ i j, 0 ≤ G i j) (hi : ∀ i j, G i j ≤ 1) :
    2*(E w (deg w G))^2 ≤ (∑ i, w i)^2 * E w (deg w G) +
      (∑ i, w i) * tri w G := by
  let d := deg w G
  let s := ∑ i, w i
  have aux (i j k : X) : G i j * G i k + G i j * G j k ≤
      G i j + G i j * G i k * G j k := by
    linarith [mul_nonneg (lo i j) (mul_nonneg
      (sub_nonneg.mpr (hi i k)) (sub_nonneg.mpr (hi j k)))]
  have point (i j : X) : d i * G i j + d j * G j i ≤
      s * G i j + E w (fun k => G i j * G i k * G j k) := by
    have h := mono w hw (aux i j)
    rw [add, times, times, add, const] at h
    rw [sym j i, mul_comm (d i), mul_comm (d j)]
    exact h
  have h := mono w hw fun i => mono w hw (point i)
  simp only [add] at h
  rw [swap w w (fun i j => d j * G j i)] at h
  have row (i : X) : E w (fun j => d i * G i j) = (d i)^2 := by
    rw [times,sq]; rfl
  simp_rw [row, times] at h
  change E w (fun i => (d i)^2) + E w (fun i => (d i)^2) ≤
    s * E w d + tri w G at h
  change 2*(E w d)^2 ≤ s^2 * E w d + s * tri w G
  have hs : 0 ≤ s := sum_nonneg fun i _ => hw i
  have v : (E w d)^2 ≤ s * E w (fun i => (d i)^2) := variance w d hw
  linarith [mul_le_mul_of_nonneg_left h hs]

/-- High-degree excess is tested only on edges within the chosen set. -/
theorem excess (w g : X → ℝ) (G : X → X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ i j, G i j ≤ 1) (hg : ∀ i, 0 ≤ g i) (cap : ∀ i, g i ≤ 1/3) :
    (E w g)^2 ≤ (E w fun i => E w fun j => G i j * g i * g j) +
      (1/9)*(E w fun i => E w fun j => 1-G i j) := by
  have h := mono w hw fun i => mono w hw fun j =>
    (show g i*g j ≤ G i j*g i*g j + (1/9)*(1-G i j) by
      have hmul : g i*g j ≤ 1/9 := by
        linarith [mul_le_mul (cap i) (cap j) (hg j) (by norm_num : (0:ℝ) ≤ 1/3)]
      linarith [mul_nonneg (sub_nonneg.mpr (hi i j)) (sub_nonneg.mpr hmul)])
  simp only [add,times,product] at h
  rw [factor w g] at h
  exact h

theorem residual (s e t u : ℝ) (hs : s ≤ 1) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (m : 2*e^2 ≤ s^2*e+s*t) (h : t ≤ 2*u^2) :
    e ≤ s^2/2+u := by
  by_contra! a
  have b : u < e := by linarith [sq_nonneg s]
  have c := mul_pos (sub_pos.mpr b) (show 0 < e-s^2/2 by linarith)
  have r := mul_nonneg hu (show 0 ≤ e-s^2/2-u by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr hs) ht]

theorem linkBound (D s c e m a z h u v : ℝ)
    (split : s+c=1) (count : D=e+2*a-c^2+m)
    (cap : a ≤ 2*c/3+z) (high : z^2 ≤ h + m/9)
    (hv : 0 ≤ v) (budget : h + m/9 ≤ v^2)
    (rest : e ≤ s^2/2+u) :
    D + (c-1/3)^2/2 ≤ 5/9 + m + u + 2*v := by
  have hz : z ≤ v := by
    by_contra! b
    linarith [mul_pos (sub_pos.mpr b) (show 0 < z+v by linarith)]
  rw [show s = 1-c by linarith] at rest
  linarith

#print axioms mantel
#print axioms excess
#print axioms residual
#print axioms linkBound
end
end LinkCounts
