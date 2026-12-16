import Finish
import StrongGain
namespace Tide
open Center

/-- The absolute degree deviation in a finite weighted instance costs at
least 18/5 times its square in edge probability. -/
theorem verifiedDegreeBound {n : ℕ} {H : Kernel (Fin n)} (h : Free H)
    (w : Fin n → ℝ) (hw : w ∈ stdSimplex ℝ (Fin n)) :
    energy H w + 18/5*deviation H w ^ 2 ≤ 219783668420166481 / 394408885067163152 :=
  slopeSharp h w hw (certify fullyPriced concreteDecomposes h)

theorem deviationLimit {n : ℕ} {H : Kernel (Fin n)} (h : Free H)
    (w : Fin n → ℝ) (hw : w ∈ stdSimplex ℝ (Fin n)) (he : 5/9 ≤ energy H w) :
    deviation H w < 21684053/10^9 := by
  by_contra! h0
  have es := pow_le_pow_left₀ (show (0:ℝ) ≤ 21684053/10^9 by norm_num) h0 2
  linarith only [verifiedDegreeBound h w hw,he,es]
#print axioms verifiedDegreeBound
#print axioms deviationLimit
end Tide
