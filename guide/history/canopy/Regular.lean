import Sharp

namespace RegularDirection
noncomputable section
set_option maxHeartbeats 1200000

def c (t : ℝ) := 3*t/4-t^2/2

lemma flip (t : ℝ) : c (1-t) = c t + (1-2*t)/4 := by unfold c; ring

lemma upper (x z : ℝ) : c x ≤ (3/4-z)*x + z^2/2 := by
  unfold c
  linarith [sq_nonneg (x-z)]

lemma product {l x r y : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (h : 0 ≤ y) (hy : y ≤ 1) :
    l*y ≤ x*y ∧ x+r*(y-1) ≤ x*y ∧ x*y ≤ r*y ∧ x*y ≤ x+l*(y-1) := by
  refine ⟨mul_le_mul_of_nonneg_right hl h, ?_, mul_le_mul_of_nonneg_right hr h, ?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy)]
  · linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hy)]

lemma tangent {r z : ℝ} (hr : r ≤ 1) (hz : z ≤ 1) :
    2*z*r-z^2 ≤ r^2 ∧
    (2*z-2*z^2/3)*r-z^2+4*z^3/9 ≤ r^2-2*r^3/9 := by
  constructor
  · linarith [sq_nonneg (r-z)]
  · have h : 0 ≤ 9-2*r-4*z := by linarith
    linarith [mul_nonneg (sq_nonneg (r-z)) h]

-- A triple outside S³ loses at most one unit when we subtract its internal pairs.
lemma residual {v w s : ℝ} (hv : 1 ≤ v) (hw : 1 ≤ w) (hs : s ≤ 1) :
    1 ≤ v+w-s := by linarith

lemma charged {u v w r b d h : ℝ}
    (hcover : r^2-b*r ≤ d) (hin : u ≤ 2*r^3/9)
    (hout : h-u ≤ v+w-d) :
    h+r^2-b*r-2*r^3/9 ≤ v+w := by linarith

lemma corner {t x m p h : ℝ} (ht : t ≤ 1/16) (hx : 0 ≤ x)
    (hx' : x ≤ 1/16) (hm : 0 ≤ m)
    (hrect : m^2-t*m ≤ 2*p) (h1 : h ≤ c t+p)
    (h2 : h ≤ c t+4*p/5+1/375) :
    h-p-x*(1-m)+x/2000 ≤ 3*(t-x)/4-t^2/2 := by
  have hlow : m^2-m/16 ≤ 2*p := by
    linarith [mul_le_mul_of_nonneg_right ht hm]
  unfold c at *
  rcases le_total m (1/4-1/2000) with H|H
  · linarith [mul_nonneg hx (sub_nonneg.mpr H)]
  · linarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr H),
      sq_nonneg (m-11/32)]

lemma around {a b d x y z : ℝ}
    (ha : a ≤ 3*(x-y)/4-x^2/2)
    (hb : b ≤ 3*(y-z)/4-y^2/2)
    (hd : d ≤ 3*(z-x)/4-z^2/2) :
    a+b+d ≤ 0 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem stability {L R T H P S : ℝ}
    (hr : 0 ≤ R) (h : 2*R+T/2000 ≤ L)
    (hbal : L = 2*R+P-H) (hsharp : H ≤ T+P-2*S/3) :
    2*S ≤ 6003*L := by linarith

end
end RegularDirection
#print axioms RegularDirection.flip
#print axioms RegularDirection.upper
#print axioms RegularDirection.product
#print axioms RegularDirection.tangent
#print axioms RegularDirection.residual
#print axioms RegularDirection.charged
#print axioms RegularDirection.corner
#print axioms RegularDirection.around
#print axioms RegularDirection.stability
