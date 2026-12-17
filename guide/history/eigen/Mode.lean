import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Mode
set_option maxHeartbeats 1000000

noncomputable section
variable {I : Type} [Fintype I]
def avg (w f : I → ℝ) := ∑ i, w i * f i

lemma add (w f g : I → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp [avg,mul_add,Finset.sum_add_distrib]
lemma smul (w f : I → ℝ) (k : ℝ) :
    avg w (fun i => k*f i) = k*avg w f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
lemma mono {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (le : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)

-- The kernel of residuals has weighted squared norm equal to its pairing
-- with the original kernel. u is the column mean, b is cellwise constant.
theorem residual (w u : I → ℝ) (h z b : I → I → ℝ)
    (id : ∀ i j, h i j = z i j + b i j + u j)
    (mean : ∀ j, avg w (fun i => z i j) = 0)
    (orth : ∀ i, avg w (fun j => b i j * z i j) = 0) :
    avg w (fun i => avg w (fun j => h i j * z i j)) =
      avg w (fun i => avg w (fun j => z i j ^ 2)) := by
  have aux (i : I) : avg w (fun j => h i j * z i j) =
      avg w (fun j => z i j^2) + avg w (fun j => u j * z i j) := by
    simp_rw [id i,add_mul,← sq]
    rw [add,add,orth i,add_zero]
  simp_rw [aux]
  rw [add]
  have hz : avg w (fun i => avg w (fun j => u j * z i j)) = 0 := by
    simp only [avg,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = (w j*u j) * avg w (fun i => z i j) := by
        unfold avg
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [mean j,mul_zero]
  rw [hz,add_zero]

-- Diagonal loss, cross gain and the restricted quadratic term.
theorem hybrid {w d g v b : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (diag : -1 ≤ avg w d)
    (gain : avg w g = avg w v)
    (restr : ∀ i, -(1/10^10)*v i ≤ b i)
    (energy : avg w (fun i => d i + (2*10^10)*g i + (10^20)*b i) ≤ 1) :
    avg w v ≤ 2/10^10 := by
  have h := mono hw restr
  rw [smul] at h
  rw [add,add,smul,smul,gain] at energy
  linarith

theorem hybridStep {quad cub : ℝ} (h : 3*(1/10^33)^2*quad+(1/10^33)^3*cub ≤ 1/10^70)
    (b : -(4*10^10)^3 ≤ cub) : quad ≤ 1 := by
  linarith

theorem curv {l e : ℝ} (pos : 0 < l)
    (bound : 3*(l/2)^2*l ≤ e) : l^3 ≤ 2*e := by
  linarith [pow_pos pos 3]

lemma variance {p v : ℝ} (a : 5/9 - 1/10^8 ≤ p)
    (h : v ≤ 2/3*p-p^2) : v ≤ (1/4)^2 := by
  nlinarith [sq_nonneg (p-(5/9-1/10^8))]

theorem gap {A B e : ℝ}
    (z : -18000*e ≤ A+B)

    (a : A < -9/10) (b : B < -9/10) : 1/10000 < e := by
  linarith

theorem restrictCost {t r : ℝ} (pos : 0 < t) (hi : t ≤ 1/2)
    (extra : r ≤ 0) :
    (t*r+2/10^20)/(1-t) ≤ 4/10^20 := by
  apply (div_le_iff₀ (by linarith : 0 < 1-t)).mpr
  linarith [mul_nonpos_of_nonneg_of_nonpos pos.le extra]

theorem twoCell {D S a b : ℝ} (d : D ≤ 2*(S+2*a))
    (_x : 0 ≤ S) (z : S^2 ≤ 2/10^10)
    (y : a ≤ 1/10^20) (clamp : b ≤ 5/10^20) :
    D + 2*a + b + 1/10^20 ≤ 1/10000 := by
  nlinarith [sq_nonneg (S-1/50000)]

theorem polynomial {e x y z : ℝ} (he : e ≤ 1/10^1300)
    (_lo : -(1/10^560) ≤ x) (hi : x ≤ 1/10^560)
    (low : -(3/10^416) ≤ y)
    (left : 0 ≤ e+x/10^85-y/10^170+z/10^255)
    (right : 0 ≤ e-x-y-z) :
    e+x/10^85-y/10^170+z/10^255 ≤ 1/10^584 ∧ e-x-y-z ≤ 1/10^329 := by
  constructor <;> linarith

theorem lifted {q q0 qm : ℝ}
    (id : (1/10^85)*q = (1+1/10^85)*q0-qm)
    (ini : -((1/10^50)^2+1/10^416) ≤ q0)
    (upper : qm ≤ (1/10^194)*(2*10^84)) :
    -(1/10^10) ≤ q := by
  linarith
end
#print axioms residual
#print axioms hybrid
#print axioms hybridStep
#print axioms curv
#print axioms variance
#print axioms gap
#print axioms restrictCost
#print axioms twoCell
#print axioms polynomial
#print axioms lifted
end Mode

namespace Mode
-- Joint control of the two endpoint charges, even for a rare colour.
theorem window {x c L U d e : ℝ} (lc : L ≤ c) (cu : c ≤ U)
    (pd : 0 ≤ d) (pe : 0 ≤ e) (bd : d ≤ 6000) (be : e ≤ 6000) :
    -6000*|x-c| ≤ d*(x-L)+e*(U-x) := by
  rcases le_total c x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_nonneg pd (show 0 ≤ x-L by linarith),mul_nonneg pe (sub_nonneg.mpr cu),
      mul_nonneg (sub_nonneg.mpr be) (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_nonneg pe (show 0 ≤ U-x by linarith),mul_nonneg pd (sub_nonneg.mpr lc),
      mul_nonneg (sub_nonneg.mpr bd) (sub_nonneg.mpr h)]

theorem rare {x y t p p' : ℝ} (ht : 0 < t) (small : t ≤ 1/2) (up : p' ≤ p)
    (good : 0 ≤ p'+2*y-x*((1-t)/t)) (budget : t*y ≤ 1/10^20) :
    x ≤ p*t/(1-t)+4/10^20 := by
  have k : (x*((1-t)/t))*t=x*(1-t) := by field_simp
  have k' := mul_nonneg ht.le good
  have k'' := mul_le_mul_of_nonneg_right up ht.le
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith : 0 < 1-t)]
  linarith

theorem tilted {Q R S c : ℝ} (h : c*S=(1+c)*Q-R) (a : 0 < c)
    (v w : ℝ) (q : -v ≤ Q) (r : R ≤ w) :
    -((1+c)*v+w)/c ≤ S := by
  rw [div_le_iff₀ a]
  linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 1+c by linarith)]

#print axioms window
#print axioms rare
#print axioms tilted
end Mode
