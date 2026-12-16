import Repair
noncomputable section
namespace Braid

structure Free (W : Type) where
  H : W → W → W → Bool
  swap : ∀ a b c, H a b c = H b a c
  rot : ∀ a b c, H a b c = H b c a
  noFour : ∀ a b i j, H a b i = true → H a b j = true →
    H i j a = true → H i j b = true → False

namespace Free
variable {W : Type} (G : Free W)
def sampled (p q : C → W) : Raw W where
  A i a b := if a = b then G.H (p a) (q a) i else G.H (p a) (p b) i
  B i j a := G.H i j (p a)
  E i j k := if G.H i j k then 1 else 0
  symA i := by
    intro a b
    by_cases h : a = b
    · subst b; rfl
    simp only [if_neg h,if_neg (Ne.symm h)]
    exact G.swap _ _ _
  symB i j := by funext a; exact G.swap _ _ _
  cyc i j k := by rw [G.rot i j k]
  cap i j k := by split <;> norm_num
  distinct i j a b hab := by
    rw [if_neg hab,if_neg hab]
    exact G.noFour (p a) (p b) i j
  threeNew i j k a h1 h2 h3 := by
    split
    · next h =>
      have h4 : G.H k (p a) i = true := by rw [G.rot,G.rot,G.swap]; exact h3
      have h5 : G.H k (p a) j = true := by rw [G.rot,G.rot]; exact h2
      exact False.elim (G.noFour i j k (p a) h h1 h4 h5)
    · exact le_rfl

/-- A deleted diagonal conflict always witnesses disagreement between
the two representatives on the same Y pair. -/
lemma charged (p q : C → W) (i j : W) (a : C)
    (h : (G.sampled p q).B i j a = true)
    (h' : (G.sampled p q).short i j a = false) : G.H i j (q a) = false := by
  let R := G.sampled p q
  have aux : clear (R.A i) a a = true ∧ clear (R.A j) a a = true := by
    change R.B i j a = true at h
    change R.short i j a = false at h'
    simpa [Raw.short,h] using h'
  have ha := (clears _ (R.symA i)).2.2.2 a a aux.1
  have hb := (clears _ (R.symA j)).2.2.2 a a aux.2
  simp only [R,sampled,ite_true] at ha hb
  apply Bool.eq_false_iff.mpr
  exact G.noFour (p a) (q a) i j ha hb h

variable [Fintype W]
def error (p q : C → W) (b x : ℝ) (z : W → ℝ) :=
  let R := G.sampled p q
  R.repairs b x z - 4/27*(x-11/9*(1-x))^2 * R.clean.missing z

theorem averaged {I : Type} [Fintype I] (ω : I → ℝ) (h0 : ∀ i, 0 ≤ ω i)
    (hw : ∑ i, ω i = 1) (p q : I → C → W) (b x : ℝ) (z : W → ℝ)
    (hz : 0 ≤ z) (hx : 11/20 ≤ x) (hM : x + total z = 1) (U : ℝ) (hu : 5/9 ≤ U)
    (hupp : ∀ i, ∀ y : W → ℝ, 0 ≤ y → y ≤ z →
      (G.sampled (p i) (q i)).clean.mass (11/9*total y) y ≤ U*(20/9*total y)^3) :
    (av ω fun i => (G.sampled (p i) (q i)).observed b x z) ≤
    5/9 + (U-5/9)*(20/9*(1-x))^3 + av ω (fun i => G.error (p i) (q i) b x z) := by
  have h : ∀ i, (G.sampled (p i) (q i)).observed b x z ≤
      5/9 + (U-5/9)*(20/9*(1-x))^3 + G.error (p i) (q i) b x z := by
    intro i
    unfold error
    linarith only [(G.sampled (p i) (q i)).repaired b x z hz hx hM U hu (hupp i)]
  have he := av_le ω h0 h
  rw [av_add,av_const ω hw] at he
  exact he
#print axioms sampled
#print axioms charged
#print axioms averaged
end Free
end Braid
