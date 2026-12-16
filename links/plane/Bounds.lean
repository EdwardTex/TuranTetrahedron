import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Plane
set_option maxHeartbeats 700000

-- Move a positive mass of letter k between two time intervals.
theorem slots (mass left right rest : ℝ) (hm : 0 < mass)
    (h : mass*left+rest=0) (g : mass*right+rest=0) :
    left=right := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show mass*(left-right)=0 by linarith)).resolve_left hm.ne'

theorem cutImpossible (p : ℝ) (h : -p=1-p) : False := by linarith
theorem xorFair (p : ℝ) (h : 1-2*p=0) : p=1/2 := by linarith

-- Mixed difference between the two internal states and a changed sign
-- has magnitude 2. The internal direction has squared norm 2.
theorem distance (k : ℝ) (cs : 2^2 ≤ 2*k) (cap : k ≤ 2) : k = 2 := by linarith

theorem bias (v u a b : ℝ) (hv : 0 < v) (h : v*(2*a-1)+u*b=0)
    (hb : b=0) : a=1/2 := by
  subst b
  have aux : v*(2*a-1)=0 := by linarith
  linarith [(mul_eq_zero.mp aux).resolve_left hv.ne']

-- The external cells use fractions a,b of rows accepting 1.
theorem fork (P w v u a b t : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hs : w+v+u=1) (ht : t ≤ a*(1-b)+b*(1-a))
    (hd : P=w^2/2+w*v+w*u+v^2*(2*a*(1-a))+u^2*(2*b*(1-b))+2*v*u*t) :
    P + (v*(2*a-1)+u*(2*b-1))^2/2 ≤ 1/2 := by
  have h := congrArg (fun x : ℝ => x^2) hs
  dsimp at h
  linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hv hu)]

theorem through (P w v u t : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hs : w+v+u=1) (ht : t ≤ 1/2)
    (hd : P=w^2/2+w*v+w*u+v^2/2+u^2/2+2*v*u*t) : P ≤ 1/2 := by
  have h := congrArg (fun x : ℝ => x^2) hs
  dsimp at h
  linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hv hu)]

-- i targets j and the two others are empty. a and b are the fractions
-- on j,k in the two orders where j accepts, c,d the corresponding
-- fractions for k. x,y are the two fractions where k accepts against i.
theorem forced (w v u a b c d x y : ℝ)
    (hw : 0 < w) (hv : 0 < v) (hu : 0 < u) (hs : w+v+u=1)
    (h0 : w ≤ v) (h1 : v ≤ u*a) (h2 : v ≤ u*b)
    (h3 : u ≤ v*c+w*x) (h4 : u ≤ v*d+w*y)
    (ha : a ≤ 1) (hb : b ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hac : a+c ≤ 1) (hbd : b+d ≤ 1) :
    w=1/3 ∧ v=1/3 ∧ u=1/3 ∧ x=1 ∧ y=1 ∧ a=1 ∧ b=1 := by
  have vu : v ≤ u := by nlinarith
  have hu' : u ≤ w := by
    have cc : c ≤ 1-a := by linarith
    have nc := mul_le_mul_of_nonneg_left cc hv.le
    have nw := mul_le_mul_of_nonneg_left hx hw.le
    -- u-v ≤ w-v + v*(u-v)/u. Equality at w=v needs care.
    by_contra! h
    have uv : v < u := by
      by_contra! h'
      have aa : 1 ≤ a := by
        apply le_of_mul_le_mul_left _ hu
        linarith
      nlinarith
    have strict := mul_pos (sub_pos.mpr uv) (sub_pos.mpr uv)
    have uu := mul_le_mul_of_nonneg_left h3 hu.le
    have vc := mul_le_mul_of_nonneg_left nc hu.le
    have va := mul_le_mul_of_nonneg_left h1 hv.le
    have uw := mul_le_mul_of_nonneg_left nw hu.le
    have wv := mul_le_mul_of_nonneg_left h0 hu.le
    linarith
  have eqw : w=1/3 := by linarith
  have eqv : v=1/3 := by linarith
  have equ : u=1/3 := by linarith
  subst w; subst v; subst u
  exact ⟨rfl,rfl,rfl,by linarith,by linarith,by linarith,by linarith⟩

-- At equal weights root j has strictly larger degree than root i.
theorem finalRow (P t : ℝ)
    (hi : 9*P ≤ 1/2+1+1/2+1+2*t)
    (hj : 9*P ≥ 1+1/2+2+2*t) : False := by linarith

-- A fourth feature point in the cone opposite b,c must coincide with a.
theorem rigidity (a b c d : ℝ) (h : a+b+c=0) (g : d+b+c=0) :
    a=d := by linarith

-- Once the spectral coordinate is constant on a part,
-- averaging its two copies recovers the independent sample.
theorem twoCopies (A B C : ℝ) :
    A+B+C = ((A+A+C)+(B+B+C))/2 := by ring

#print axioms rigidity
#print axioms twoCopies
#print axioms slots
#print axioms cutImpossible
#print axioms xorFair
#print axioms distance
#print axioms bias
#print axioms fork
#print axioms through
#print axioms forced
#print axioms finalRow
end Plane
