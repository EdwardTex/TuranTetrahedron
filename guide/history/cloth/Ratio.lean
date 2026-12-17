import Energy
namespace Cloth
noncomputable section
lemma tilt {U V U' V' : ℝ} (pu : 0<U) (pv : 0<V) (nv : 0≤V')
    (cmp : U'^3*V^2 ≤ U^3*V'^2) :
    3*V*U' ≤ U*(V+2*V') := by
  by_contra! h
  have nn : 0 ≤ U*(V+2*V') := by positivity
  have strict : (U*(V+2*V'))^3 < (3*V*U')^3 := by
    have b := sub_pos.mpr h
    have d : 0 < 3*V*U' := nn.trans_lt h
    have t := mul_pos b (show 0 < (3*V*U')^2+(3*V*U')*(U*(V+2*V'))+(U*(V+2*V'))^2 by positivity)
    linarith only [t]
  have a := mul_nonneg (sub_nonneg.mpr cmp) pv.le
  have c := mul_nonneg (show 0 ≤ U^3*(V+8*V') by positivity) (sq_nonneg (V'-V))
  linarith only [strict,a,c]

lemma scale {W F V e : ℝ} (uw : W ≤ 9) (nv : 0 < V) (fv : F ≤ V)
    (bad : 256^3*V^2 < (W-5)^3) (pos : 5 < W) (fix : e*(W-5)=4*V) :
    0 < e ∧ e ≤ 1/110 ∧ 3*F + e*(5+256758*e^2) < e*W := by
  have d := sub_pos.mpr pos
  have pe : 0 < e := pos_of_mul_pos_left (show 0 < e*(W-5) by linarith) d.le
  have h : 1048576 * e^2 < W-5 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (W-5))
    linarith only [bad,congrArg (fun x : ℝ => x^2) fix]
  have bound : e ≤ 1/110 := by
    by_contra! he
    nlinarith
  refine ⟨pe,bound,?_⟩
  linarith only [mul_lt_mul_of_pos_left h pe,fix,fv,show 0 < e^3 by positivity]

variable {V : Type} [Fintype V] {m : Mass V} {e : ℝ} {A B C : Row m e}
theorem coefficient (I : Inside A) (J : Inside B) (K : Inside C)
    (P : Step A B) (Q : Step B C) (R : Step C A)
    (u : common I P) (v : common J Q) (w : common K R)
    (W F D : ℝ) (uw : W ≤ 9) (nv : 0 < D) (fv : F ≤ D)
    (fix : e*(W-5)=4*D) (hd : 2-e ≤ A.G+B.G+C.G)
    (loss : e*(W-total I J K P Q R) ≤ 3*F) :
    (W-5)^3 ≤ 256^3*D^2 := by
  by_contra! bad
  have pos : 5 < W := by
    by_contra! s
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (W-5)) (sub_nonpos.mpr s)
    linarith [sq_nonneg D]
  obtain ⟨pe,be,lt⟩ := scale uw nv fv bad pos fix
  have t := clean_bound I J K P Q R pe.le be hd u v w
  linarith only [loss,lt,mul_le_mul_of_nonneg_left t pe.le]
lemma sharp (t : ℝ) : ((5+t^2)-5)^3 = (t^3)^2 := by ring
lemma cubic (x z h k : ℝ) (hz : 0 ≤ z) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    -x^3*h^3/9 + (1280/3)*x^2*z*h^2 - x^2*z*k^2/3 +
      3*x*z^2*126000*k + z^3 ≤ 109000000000*z^3 := by
  have a := mul_nonneg (sq_nonneg (x*h-2560*z)) (show 0≤x*h+1280*z by positivity)
  have b := mul_nonneg (sq_nonneg (x*k-567000*z)) hz
  linarith only [a,b,show 0 ≤ z^3 by positivity]
#print axioms coefficient
#print axioms cubic
