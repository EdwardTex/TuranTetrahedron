import Proof
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]
variable (w : V → ℝ) (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)

theorem joint (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hf : permits u t f) :
    (oldDegree w u t - 5/9) + (av w fun i => rate (u i)*(degree w u t f i - 5/9)) +
       defects w u / 120000 ≤ 0 :=
  pay w u t f h0 hw (aggregate w u t f h0 hf)

theorem anchored (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (hf : permits u t f)
    (hdeg : ∀ i, 5/9 ≤ degree w u t f i) :
    oldDegree w u t + defects w u / 120000 ≤ 5/9 :=
  stable w u t f h0 hw (aggregate w u t f h0 hf) hdeg

def localOld (i : J) (a : M) (r : ℝ) : ℝ :=
  3*(size a : ℝ) - 5 - 2*r*(loss i : ℝ)
def localNew (i : J) (a b : M) (e r : ℝ) : ℝ :=
  3*r*((size a : ℝ)+(size b : ℝ)) - 10*r - r^2*(loss i : ℝ) - 5 + 9*e

theorem lineTest : ∀ (i : J) (a b : M),
  price i * (27*(size a + size b)-90-22*loss i) ≤ 10*1000000000000*loss i := by
  native_decide

theorem line (i : J) (a b : M) (e r : ℝ) (hr : 11/9 ≤ r) :
   81 * (localOld i a r + rate i * localNew i a b e r +
       (8/9)*(r-11/9)*(loss i : ℝ)+(4/9)*rate i*(r-11/9)^2*(loss i : ℝ)) ≤
     3600 * ((old i a - 5/9) + rate i*(fresh i a b e - 5/9)) := by
  have h : rate i * (27*((size a : ℝ)+size b)-90-22*loss i) ≤ 10*(loss i : ℝ) := by
    have h0 : (price i:ℝ) * (27*((size a : ℝ)+size b)-90-22*loss i) ≤
        10*1000000000000*(loss i:ℝ) := by exact_mod_cast lineTest i a b
    unfold rate
    linarith only [h0]
  have hl : (0:ℝ) ≤ loss i := by exact_mod_cast (pricesOK i).2.2.2.2
  have hp : (0:ℝ) ≤ rate i := by
    have h0 : (0:ℝ) ≤ price i := by exact_mod_cast (pricesOK i).1
    unfold rate
    positivity
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)
  have h2 := mul_nonneg (sq_nonneg (r-11/9)) (mul_nonneg hp hl)
  have hx : (val (tag i) : ℝ) = 5 - loss i := by unfold loss; push_cast; ring
  unfold localOld localNew old fresh
  rw [hx]
  linarith only [h1,h2]
#print axioms joint
#print axioms anchored
#print axioms line
end Braid
