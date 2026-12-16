import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Quad
set_option maxHeartbeats 1000000

-- An independent class of positive mass can be added on top of
-- the smaller external sign class.
theorem augment (w p z t : ℝ) (hw : 0<w) (hp : 0<p) (h : t ≤ z)
    (hi : w*p+z ≤ t) : False := by linarith [mul_pos hw hp]

-- The alternating part is a coboundary with zero weighted row means.
theorem skew (a b u v m : ℝ) (c : a-b=u-v)
    (l : u-m=0) (r : v-m=0) : a=b := by linarith

-- A single outgoing destination, a witness class of mass t, and the
-- rest of the states with loops. Setting t to one is strictly better.
theorem single (w f t : ℝ) (hw : 0<w) (hf : w ≤ f)
    (ht : t<1) : w*(1-t^2)+2*f*t < 2*f := by
  have h := mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne'))
  linarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr ht.le)]

-- A source with two full destinations leaves a three-cycle.
theorem double (a b s t u P C : ℝ) (ha : 0<a) (hb : 0<b)
    (out : b ≤ 2*a) (tot : 3*a+b=1) (ht : t ≤ 1)
    (hC : C ≤ 5*a^2) (hP : 5/9 ≤ P)
    (j : P=C+b^2*(1-u)+2*a*b*(s+t))
    (k : P=C+b^2+2*a*b*s) (l : P=C+b^2+2*a*b*t)
    (hu : 0<u) (charge : u ≤ t) : False := by
  have h : b*u=2*a*t := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show b*(b*u-2*a*t)=0 by linarith)).resolve_left hb.ne'
  have eq : b=2*a := by
    by_contra ne
    have lt := lt_of_le_of_ne out ne
    linarith [mul_lt_mul_of_pos_right lt hu, mul_le_mul_of_nonneg_left charge ha.le]
  have aa : a=1/5 := by linarith
  have bb : b=2/5 := by linarith
  rw [aa, bb] at l
  rw [aa] at hC
  linarith

-- The two blanks point towards the fourth vertex.
theorem absent (a b P : ℝ) (ha : 0<a) (tot : 3*a+b=1) (hP : 5/9 ≤ P)
    (h : P ≤ 3*a^2+b^2+4*a*b) (hb : b≤a) (h0 : 0≤b) : False := by
  have e := congrArg (fun x : ℝ => x^2) tot
  dsimp at e
  linarith [sq_pos_of_pos ha, mul_le_mul_of_nonneg_right hb ha.le,
    mul_le_mul_of_nonneg_right hb h0]

theorem present (a b P X Y u v t x y : ℝ) (ha : 0<a) (hb : 0<b)
    (tot : 3*a+b=1) (hP : 5/9 ≤ P)
    (hi : P=2*a*b+a^2*(X+Y+2*(u+v+t)))
    (hx : X ≤ 1-x^2) (hy : Y ≤ 1-y^2)
    (hu : u+t ≤ 1+(1-v)*x) (hv : v≤y) (hm : x≤1) : False := by
  have h : X+Y+2*(u+v+t) ≤ 5 := by
    linarith [sq_nonneg (1-x-y), mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hv)]
  have e := congrArg (fun z : ℝ => z^2) tot
  dsimp at e
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a), mul_pos ha hb, sq_nonneg b]

-- In a maximum link with row sums (1,2,2), consider a BC edge.
-- p is the internal B deficit of its B endpoint, q its C degree;
-- r is the B degree of its C endpoint.
theorem bc (p q r s t u : ℝ)
    (b : 1-p+q+s=2) (c : u+r+t=2)
    (a : s+t ≤ 1) (h : r ≤ p) (hq : q ≤ 1) (hu : u ≤ 1) :
    q=1 ∧ r=p ∧ s=p ∧ t=1-p ∧ u=1 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

-- A's degree is one. Averaging over A gives an even shorter finish.
theorem rigid (p e : ℝ)
    (he : 0 ≤ e) (deg : e+p*p+(1-p)+(1-p)=1) : p=1 := by
  by_contra ne
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

-- Two triangles sharing one class. Rows summed over the two off-plane
-- vertices are known from the vector relation.
theorem overlap (acd abe ace bcd bbd bbe : ℝ)
    (a : (1+acd)+(abe+ace)=4) (ha : acd≤1) (hb : abe≤1) (hc : ace≤1)
    (c : (acd+bcd)+ace=3)
    (b : (bbd+bcd)+(abe+bbe)=3) (hd : bbd=0) :
    acd=1 ∧ abe=1 ∧ ace=1 ∧ bcd=1 ∧ bbe=1 := by
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

-- Solving in one projected coordinate after a support exchange.
theorem pivot (w x y : ℝ) (hw : 0<w) (h : w*x=w*y) : x=y := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show w*(x-y)=0 by linarith)).resolve_left hw.ne'

-- A vector on which a PSD form vanishes is in its kernel.
-- Test the mixed term against an arbitrary second vector.
theorem radical (xy yy : ℝ) (psd : ∀ s : ℝ, 0 ≤ 2*s*xy+yy) : xy=0 := by
  by_contra ne
  have h := psd ((-1-yy)/(2*xy))
  rw [mul_comm 2, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne)] at h
  linarith

-- A projected column equals the column at a vertex of the triangle.
-- A lower bound on the diagonal co-degree leaves no extra component.
theorem noExtra (P diag off : ℝ) (h : 1/3 ≤ diag) (o : off=1/3)
    (psd : 0 ≤ (P-diag)+(P-1/3)-2*(P-off)) :
    (P-diag)+(P-1/3)-2*(P-off)=0 := by linarith

-- The two distinct spectral points in a split class would have
-- squared distance zero in the original coordinates.
theorem collapse (P a b c d : ℝ) (u : a=b) (v : b=c)
    (dist : d=(P-a)+(P-c)-2*(P-b)) (hd : 0<d) : False := by linarith

#print axioms radical
#print axioms noExtra
#print axioms collapse
#print axioms pivot
#print axioms augment
#print axioms skew
#print axioms single
#print axioms double
#print axioms absent
#print axioms present
#print axioms bc
#print axioms rigid
#print axioms overlap
end Quad
