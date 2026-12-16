import Bridge
noncomputable section
namespace Loom
def gain (H Z A B D E R G K : ℝ) : ℝ :=
  H + 3*Z^2*(A*G+B*K)-3*Z*(A^2*D + 2*A*B*E + B^2*R)
def trim (t c Z : ℝ) := min t (c*Z/2)
lemma oneClip (t c Z D G : ℝ) (hz : 0 ≤ Z) (hg : G ≤ c*D) :
   Z*t*G-t^2*D+(t-trim t c Z)^2*D ≤
      Z*(trim t c Z)*G-(trim t c Z)^2*D := by
  unfold trim
  rcases le_total t (c*Z/2) with h|h
  · rw [min_eq_left h]
    simp
  · rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hz (sub_nonneg.mpr h))]
theorem clip (H Z A B D E R G K : ℝ) (hz : 0 ≤ Z) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hg : G ≤ C*D) (hk : K ≤ 2*C*R) :
   let x := trim A C Z
   let y := trim B (2*C) Z
   0 ≤ x ∧ 0 ≤ y ∧ x ≤ A ∧ y ≤ B ∧ x+y ≤ 3*C*Z/2 ∧
   gain H Z A B D E R G K +
      3*Z*((A-x)^2*D+(B-y)^2*R+2*(A*B-x*y)*E) ≤ gain H Z x y D E R G K ∧
   gain H Z A B D E R G K ≤ gain H Z x y D E R G K := by
  intro x y
  have h0 : 0 ≤ C := by linarith [cBound]
  have hx : 0 ≤ x := le_min ha (by positivity)
  have hy : 0 ≤ y := le_min hb (by positivity)
  have hx' : x ≤ A := min_le_left _ _
  have hy' : y ≤ B := min_le_left _ _
  refine ⟨hx,hy,hx',hy',?_,?_⟩
  · have xa : x ≤ C*Z/2 := min_le_right _ _
    have yb : y ≤ 2*C*Z/2 := min_le_right _ _
    linarith only [xa,yb]
  · have ab : 0 ≤ A*B-x*y := sub_nonneg.mpr (mul_le_mul hx' hy' hy ha)
    have h1 := mul_le_mul_of_nonneg_left (oneClip A C Z D G hz hg) hz
    have h2 := mul_le_mul_of_nonneg_left (oneClip B (2*C) Z R K hz hk) hz
    constructor
    · unfold gain
      dsimp [x,y]
      linarith only [h1,h2]
    · have hu : 0 ≤ 3*Z*((A-x)^2*D+(B-y)^2*R+2*(A*B-x*y)*E) := by positivity
      unfold gain
      dsimp [x,y] at hu ⊢
      linarith only [h1,h2,hu]
theorem contract (H Z A B D E R G K U : ℝ) (hz : 0 ≤ Z) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hg : G ≤ C*D) (hk : K ≤ 2*C*R) (hu : 5/9 ≤ U)
    (bound : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ A → y ≤ B → x+y ≤ 3*C*Z/2 →
       gain H Z x y D E R G K ≤ (U-5/9)*(x+y+Z)^3) :
    gain H Z A B D E R G K ≤ (U-5/9)*((1+3*C/2)*Z)^3 := by
  obtain ⟨h1,h2,h3,h4,h5,_,h7⟩ := clip H Z A B D E R G K hz ha hb hd he hr hg hk
  apply h7.trans
  apply (bound _ _ h1 h2 h3 h4 h5).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
  apply pow_le_pow_left₀ (add_nonneg (add_nonneg h1 h2) hz)
  linarith only [h5]

theorem barrier (Z A B D E R G K : ℝ) (hz : 0 ≤ Z) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hg : G ≤ C*D) (hk : K ≤ 2*C*R)
    (eq : Z*G > 2*(A*D+B*E)) (em : Z*K > 2*(A*E+B*R)) :
    A+B < 3*C*Z/2 := by
  have a : A < C*Z/2 := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left hg hz,eq,mul_nonneg hb he,
      mul_le_mul_of_nonneg_right h hd]
  have b : B < C*Z := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left hk hz,em,mul_nonneg ha he,
      mul_le_mul_of_nonneg_right h hr]
  linarith
#print axioms clip
#print axioms contract
#print axioms barrier
end Loom
