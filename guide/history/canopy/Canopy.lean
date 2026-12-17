import Balance
import Join
namespace Canopy
set_option maxHeartbeats 1200000
noncomputable section
open Finset
lemma tangency {a y D J err : ℝ} (h : y*D-J ≤ a*y^2+y^3/3+err)
    (q : a^2+D=(a+y)^2) :
    2*(a+y)^3+a^3 ≤ 3*(a^3+a*D+J+err) := by
  linarith only [h,congrArg (fun z => (a+y)*z) q]
lemma potential {t a D J err h Q : ℝ} (ht : 0 ≤ t) (_ha : 0 ≤ a)
    (hd : 0 ≤ D) (hh : h-Q ≤ (max (a-t) 0)^3/3)
    (hn : 0 ≤ J) (he : 0 ≤ err)
    (hy : a ≤ t → (t-a)*D-J ≤ a*(t-a)^2+(t-a)^3/3+err) :
    (t-a)*(a^2+D)-J+h-Q ≤ (t^3-a^3)/3+err := by
  rcases le_total a t with e|e
  · rw [max_eq_right (by linarith : a-t ≤ 0)] at hh
    linarith only [hy e,hh]
  rw [max_eq_left (by linarith : 0 ≤ a-t)] at hh
  linarith only [hh,hn,he,mul_nonneg (sub_nonneg.mpr e) hd,
    mul_nonneg ht (sq_nonneg (a-t)),pow_nonneg (sub_nonneg.mpr e) 3]
theorem across {a b c ea eb ec na nb nc R p : ℝ}
    (cycle : 9*p-5+2*R = na+nb+nc)
    (x : na ≤ (c^3-a^3)/3+ea)
    (y : nb ≤ (a^3-b^3)/3+eb)
    (z : nc ≤ (b^3-c^3)/3+ec) :
    9*p-5+2*R ≤ ea+eb+ec := by linarith
#print axioms tangency
#print axioms potential
#print axioms across
end
end Canopy
