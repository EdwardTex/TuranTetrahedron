import Forward
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
set_option maxHeartbeats 1600000
variable {V Y : Type} [Fintype V] [Fintype Y]
variable (m : Mass V) (n : Mass Y) {P Q R : Row V Y}
def cost (f g : V → ℝ) (a b : ℝ) := av m fun i => (a*f i-b*g i)^2
theorem exactCost (f g : V → ℝ) (a b : ℝ) :
    cost m f g a b = a^2*rms m f + b^2*rms m g - 2*a*b*pair m f g := by
  unfold cost pair rms
  rw [←left,←left,←left,←plus,←minus]
  apply cong; intro i; ring

variable (J : Front P) (Z : Sector P Q) (x w : ℝ)
def localGain := -x^3*rms m (xRoot m J) + x^2*w*forward m n J +
                  x*w^2*back m n Z - w^3*rms n (yRoot n Z)
def penalty := x*cost m (load n P.U) (xRoot m J) w x +
               w*cost n (width m Q) (yRoot n Z) x w
theorem penalty_nn (hx : 0 ≤ x) (hw : 0 ≤ w) : 0 ≤ penalty m n J Z x w :=
  add_nonneg (mul_nonneg hx (pos _ (fun _ => sq_nonneg _)))
    (mul_nonneg hw (pos _ (fun _ => sq_nonneg _)))
def transfer (L : Row V Y) :=
   x*w^2*energy m n L.U + x^2*w*rms n (width m L) + 2*x*w^2*holes m n L
def fee (L : Row V Y) := (x-w)*miss m n L + (x-2*w)*holes m n L
theorem one (hx : 0 ≤ x) (hw : 0 ≤ w) :
    localGain m n J Z x w ≤ -penalty m n J Z x w + transfer m n x w Q -
      transfer m n x w P - 2*x*w*fee m n x w P := by
  have h := frontBound m n J
  change forward m n J ≤ 2*pair m (load n P.U) (xRoot m J) - rms n (width m P)
    - 2*miss m n P - 2*holes m n P at h
  have k := sectorBound m n Z
  change back m n Z ≤ -2*rms m (load n P.U) + rms m (load n Q.U) +
    2*pair n (width m Q) (yRoot n Z) + 2*miss m n P + 2*holes m n P + 2*holes m n Q at k
  unfold localGain penalty fee transfer
  rw [exactCost,exactCost]
  change _ ≤ _ + (x*w^2*rms m (load n Q.U) + _ + _) -
    (x*w^2*rms m (load n P.U) + _ + _) - _
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ x^2*w by positivity),
    mul_le_mul_of_nonneg_left k (show 0 ≤ x*w^2 by positivity)]

variable (K : Front Q) (I : Front R) (W : Sector Q R) (L : Sector R P)
def density (dx dy : ℝ) :=
  (x^3*(5-rms m (xRoot m J)-rms m (xRoot m K)-rms m (xRoot m I)-dx) +
   x^2*w*(15+forward m n J+forward m n K+forward m n I) +
   x*w^2*(15+back m n Z+back m n W+back m n L) +
   w^3*(5-rms n (yRoot n Z)-rms n (yRoot n W)-rms n (yRoot n L)-dy))/9
theorem cyclic (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1) (dx dy : ℝ) :
   9*(density m n J Z x w K I W L dx dy-5/9) ≤
    -penalty m n J Z x w - penalty m n K W x w - penalty m n I L x w -
    2*x*w*(fee m n x w P+fee m n x w Q+fee m n x w R) - x^3*dx-w^3*dy := by
  have h := one m n J Z x w hx hw
  have k := one m n K W x w hx hw
  have i := one m n I L x w hx hw
  unfold localGain at h k i
  unfold density
  linarith only [h,k,i,congrArg (fun a : ℝ => a^3) s]
theorem fiveNinths (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1)
    (budget : 0 ≤ fee m n x w P + fee m n x w Q + fee m n x w R)
    {dx dy : ℝ} (a : 0 ≤ dx) (b : 0 ≤ dy) :
    density m n J Z x w K I W L dx dy ≤ 5/9 := by
  linarith only [cyclic m n J Z x w K I W L hx hw s dx dy,
    penalty_nn m n J Z x w hx hw,penalty_nn m n K W x w hx hw,penalty_nn m n I L x w hx hw,
    mul_nonneg (show 0 ≤ 2*x*w by positivity) budget,
    mul_nonneg (pow_nonneg hx 3) a,mul_nonneg (pow_nonneg hw 3) b]
theorem fee_nn (hw : 0 ≤ w) (ratio : 2*w ≤ x) (A : Row V Y) : 0 ≤ fee m n x w A := by
  apply add_nonneg
  · exact mul_nonneg (by linarith) (pos _ fun _ => pos _ fun _ => pos _ fun _ => zn _)
  · exact mul_nonneg (by linarith) (pos _ fun _ => pos _ fun _ => pos _ fun _ => zn _)
theorem smallSide (hx : 0 ≤ x) (hw : 0 ≤ w) (s : x+w=1) (ratio : 2*w ≤ x)
    {dx dy : ℝ} (a : 0 ≤ dx) (b : 0 ≤ dy) :
    density m n J Z x w K I W L dx dy ≤ 5/9 :=
  fiveNinths m n J Z x w K I W L hx hw s (add_nonneg (add_nonneg
    (fee_nn m n x w hw ratio P) (fee_nn m n x w hw ratio Q)) (fee_nn m n x w hw ratio R)) a b
#print axioms cyclic
#print axioms fiveNinths
#print axioms smallSide
