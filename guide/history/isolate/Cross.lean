import Rect
namespace Cross
set_option maxHeartbeats 1800000
-- The two disjoint pieces are a full square W^2 and an arbitrary exterior graph.
lemma high {u s m a : ℝ} (hu : 0 ≤ u) (hm : m ≤ a) (b : ℝ) :
    2*u*s-(s-m)^2-b^2 ≤ max (u^2+2*u*a-b^2) 0 := by
  linarith only [sq_nonneg (s-m-u),mul_nonneg hu (sub_nonneg.mpr hm),
    le_max_left (u^2+2*u*a-b^2) (0:ℝ)]
lemma low {u s b a : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : s ≤ b)
    (hb : b ≤ a) (m : ℝ) :
    2*u*s-(s-m)^2-b*s ≤ max (u^2+2*u*a-b^2) 0 := by
  rcases le_total (2*u) b with hh|hh
  · linarith only [mul_nonneg (sub_nonneg.mpr hh) hs,sq_nonneg (s-m),
      le_max_right (u^2+2*u*a-b^2) (0:ℝ)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs'),
      mul_nonneg hu (sub_nonneg.mpr hb),sq_nonneg (s-m),sq_nonneg u,
      le_max_left (u^2+2*u*a-b^2) (0:ℝ)]

noncomputable def budget (z r : ℝ) := z^4/4-z^6/40-(z^2*r-r^2-r^3/3)
lemma residual {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 ≤ r) :
    0 ≤ budget z r := by
  unfold budget
  linarith only [Rect.residual hz hz' hr,
    mul_nonneg hz (sq_nonneg (max (r-7/12*z) 0))]
lemma short {z r : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 ≤ r)
    (hx : r ≤ 21/100*z^2) : z^4/20 ≤ budget z r := by
  unfold budget
  linarith only [Rect.downShort hz hz' hx,show 0 ≤ r^3 by positivity,
    mul_nonneg hz (sq_nonneg (max (r-7/12*z) 0))]

-- A derivative-free lower bound on the change of the potential.
noncomputable def L (s : ℝ) := 583/1000-s/4+s^3/40
lemma Lmin {s : ℝ} (hs : 0 ≤ s) (_hs' : s ≤ 1) :
    358/1000+(7/40)*(1-s) ≤ L s := by
  unfold L
  linarith only [mul_nonneg (sq_nonneg (s-1)) (show 0 ≤ s+2 by linarith)]
lemma Ldiff {s u : ℝ} (hu : 0 ≤ u) (h : u ≤ s) : L u - L s ≤ (s-u)/4 := by
  unfold L
  have hs := hu.trans h
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s^2+s*u+u^2 by positivity)]
lemma growth {s u y : ℝ} (hu : 0 ≤ u) (hs : u ≤ s) (hs' : s ≤ 1)
    (hy : 0 ≤ y) (he : s-u = y*(1-s)) :
    L u*u^3 + 1074/1000*y*u^2 ≤ L s*(u+y)^3 := by
  have h := Lmin (hu.trans hs) hs'
  have h0 : 0 ≤ L s := by linarith
  have eq := congrArg (fun v : ℝ => v*u^3) he
  dsimp at eq
  linarith only [mul_le_mul_of_nonneg_right (Ldiff hu hs) (show 0 ≤ u^3 by positivity),
    mul_le_mul_of_nonneg_right h (show 0 ≤ y*u^2 by positivity),
    mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ y*u^2 by positivity),
    mul_nonneg (sub_nonneg.mpr hs') (mul_nonneg (show 0 ≤ y*u^2 by positivity)
      (show 0 ≤ 1-u by linarith)),eq,
    show 0 ≤ L s*u*y^2 by positivity,show 0 ≤ L s*y^3 by positivity]
lemma combine {z u y r F P : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hr : 0 ≤ r) (hy : r ≤ y) (hf : F ≤ 21/100*u^2)
    (hbase : F ≤ L u*u^3) (hshort : (1+z^3)*F ≤ L u*u^3+z^4/20)
    (hp : L u*u^3+1074/1000*y*u^2 ≤ P) :
    (1+z^3)*F ≤ P+budget z r := by
  have h0 := hr.trans hy
  rcases le_total y (21/100*z^2) with h|h
  · linarith only [hshort,hp,short hz hz' hr (hy.trans h),show 0 ≤ y*u^2 by positivity]
  · linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ z^3 by positivity),
      mul_le_mul_of_nonneg_right h (sq_nonneg u),
      mul_nonneg (sub_nonneg.mpr hz') (sq_nonneg (z*u)),
      residual hz hz' hr,hbase,hp,show 0 ≤ y*u^2 by positivity]
#print axioms high
#print axioms low
#print axioms residual
#print axioms short
#print axioms Lmin
#print axioms Ldiff
#print axioms growth
#print axioms combine
end Cross
