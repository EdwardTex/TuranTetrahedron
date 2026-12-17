import Count
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
set_option maxHeartbeats 1200000

/-- The three diagonal losses cover the price of trimming reverse links. -/
theorem diagonal {x w δ s k g : ℝ}
    (hw : 0 ≤ w) (hr : 2*w ≤ x) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hg : k^2 + δ*(1-k) ≤ g) :
    -x^3*g + 2*x^2*w*s*k - x*w^2*s^2 - x^2*w*δ*(1+s) + 4*x*w^2*δ
    ≤ -(x*(x*k-w*s-x*δ/2)^2) - x*w^2*δ := by
  have hx : 0 ≤ x := by linarith
  have h : 0 ≤ x^2*(1-δ/4) + x*w-5*w^2 := by
    linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 3*x+10*w by positivity)]
  linarith only [mul_nonneg (mul_nonneg hx hd) h,
    mul_le_mul_of_nonneg_left hg (pow_nonneg hx 3)]

variable {V Y : Type} [Fintype V] [Fintype Y] (m : Mass V) (n : Mass Y)
def amount (m : Mass V) (n : Mass Y) (U : Y → V → Prop) :=
  av m (load n U)
lemma swapLoad (U : Y → V → Prop) :
    amount m n U = av n (fun y => m.vol (U y)) := by
  unfold amount load
  rw [flip m n]
  simp only [mark]

theorem finitePoint (U : Y → V → Prop) (k g : V → ℝ)
    {x w δ : ℝ} (hw : 0 ≤ w) (hr : 2*w ≤ x) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hg : ∀ i, (k i)^2 + δ*(1-k i) ≤ g i) :
    -x^3*av m g + 2*x^2*w*pair m (load n U) k - x*w^2*energy m n U -
      x^2*w*δ*(1+av n (fun y => m.vol (U y))) + 4*x*w^2*δ ≤ -x*w^2*δ := by
  have l := mono m fun i => (diagonal (s:=load n U i) hw hr hd hu (hg i)).trans
    (show -(x*(x*k i-w*load n U i-x*δ/2)^2) - x*w^2*δ ≤ -x*w^2*δ by
      linarith only [mul_nonneg (show 0 ≤ x by linarith) (sq_nonneg (x*k i-w*load n U i-x*δ/2))])
  rw [←swapLoad]
  unfold amount energy pair
  simp only [mul_assoc,plus,minus,left,const] at l ⊢
  linarith only [l]

theorem finiteSector (P Q : Row V Y) (Z : Sector P Q) (k g : V → ℝ)
    {x w δ E R : ℝ} (hw : 0 ≤ w) (hr : 2*w ≤ x) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hg : ∀ i, (k i)^2 + δ*(1-k i) ≤ g i)
    (hf : E ≤ 2*pair m (load n P.U) k - rms n (width m P) -
       2*miss m n P-2*holes m n P-δ*(1+tot m n P))
    (hb : R ≤ back m n Z + 4*δ) :
    -x^3*av m g+x^2*w*E+x*w^2*R-w^3*rms n (yRoot n Z) ≤
    transfer m n x w Q-transfer m n x w P-x*w^2*δ := by
  have hx : 0 ≤ x := by linarith
  have h := finitePoint m n P.U k g hw hr hd hu hg
  have t := squares n (width m Q) (yRoot n Z) x w
  have b := sectorBound m n Z
  change back m n Z ≤ -2*energy m n P.U + energy m n Q.U +
    2*pair n (width m Q) (yRoot n Z) + 2*miss m n P + 2*holes m n P + 2*holes m n Q at b
  have a := fee_nn m n x w hw hr P
  unfold transfer
  unfold fee at a
  unfold tot at hf
  linarith only [h,mul_le_mul_of_nonneg_left hf (show 0 ≤ x^2*w by positivity),
    mul_le_mul_of_nonneg_left (hb.trans (add_le_add_right b (4*δ))) (show 0 ≤ x*w^2 by positivity),
    mul_le_mul_of_nonneg_left t hw,mul_nonneg (show 0 ≤ 2*x*w by positivity) a]
#print axioms finiteSector
