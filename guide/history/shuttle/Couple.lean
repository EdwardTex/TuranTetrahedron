import Avg
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
variable {V Y : Type} [Fintype V] [Fintype Y]
def load (n : Mass Y) (U : Y → V → Prop) (i : V) := av n (fun j => z (U j i))
def energy (m : Mass V) (n : Mass Y) (U : Y → V → Prop) :=
  av m (fun i => (load n U i)^2)
def rms (m : Mass V) (f : V → ℝ) := av m (fun i => f i^2)
def pair (m : Mass V) (f g : V → ℝ) := av m (fun i => f i*g i)
theorem transpose (m : Mass V) (n : Mass Y) (U : Y → V → Prop) (u : V → ℝ) :
    av n (fun j => av m fun i => z (U j i)*u i) = pair m (load n U) u := by
  unfold pair load
  rw [flip n m]
  simp only [right]
theorem squares (m : Mass V) (f g : V → ℝ) (a b : ℝ) :
    2*a*b*pair m f g ≤ a^2*rms m f + b^2*rms m g := by
  unfold pair rms
  rw [←left,←left,←left,←plus]
  apply mono
  intro i; linarith only [sq_nonneg (a*f i-b*g i)]
theorem rootbound {l a b : ℝ} (h : l^2 ≤ a+b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    l ≤ Real.sqrt a + Real.sqrt b := by
  apply le_of_not_gt
  intro gt
  have k := add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  linarith only [h,Real.sq_sqrt ha,Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b),
    mul_pos (sub_pos.mpr gt) (show 0 < l+(Real.sqrt a+Real.sqrt b) by linarith)]
theorem couple (m : Mass V) (n : Mass Y) (U : Y → V → Prop)
    (f : Y → V → ℝ) (p : V → ℝ) (g : Y → ℝ)
    (nn : ∀ i, 0 ≤ p i) (gn : ∀ j, 0 ≤ g j)
    (outside : ∀ j i, ¬U j i → f j i = 0)
    (cost : ∀ j i, (f j i)^2 ≤ g j+p i) :
    2*av n (fun j => av m (f j)) - av m p ≤
    energy m n U + 2*pair n (fun j => m.vol (U j)) (fun j => Real.sqrt (g j)) := by
  let h := fun i => Real.sqrt (p i)
  let k := fun j => Real.sqrt (g j)
  have s : av n (fun j => av m (f j)) ≤
      pair n (fun j => m.vol (U j)) k + pair m (load n U) h := by
    rw [←transpose]
    unfold pair
    rw [←plus]
    apply mono
    intro j
    change _ ≤ m.vol (U j)*k j + _
    rw [←mark,←right,←plus]
    apply mono
    intro i
    by_cases u : U j i
    · rw [z_yes u,one_mul,one_mul]
      exact rootbound (cost j i) (gn j) (nn i)
    · rw [outside j i u,z_no u,zero_mul,zero_mul,zero_add]
  have a : rms m h = av m p := by
    apply cong; intro i; exact Real.sq_sqrt (nn i)
  have t := squares m (load n U) h 1 1
  rw [a] at t
  change _ ≤ rms m (load n U)+2*pair n (fun j => m.vol (U j)) k
  linarith only [s,t]
#print axioms couple
