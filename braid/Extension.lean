import Consequence
import Masks
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]

/-- A finite extension of the balanced cyclic triple. A i a b denotes
the face iab; B i j a denotes ija. The third table may be fractional.
We do not need tetrahedron-freeness entirely within V. -/
structure Extension (V : Type) where
  A : V → C → C → Bool
  B : V → V → C → Bool
  E : V → V → V → ℝ
  symA : ∀ i, sym (A i)
  symB : ∀ i j, B i j = B j i
  cyc : ∀ i j k, E i j k = E j k i
  cap : ∀ i j k, E i j k ≤ 1
  oneNew : ∀ i, freeOne (A i)
  twoNew : ∀ i j, freeTwo (A i) (A j) (B i j)
  threeNew : ∀ i j k a, B i j a = true → B j k a = true →
    B k i a = true → E i j k ≤ 0

namespace Extension
variable (G : Extension V)
omit [Fintype V] in
theorem packTag (i : V) : ∃ j : J, tag j = pack (G.A i) := by
  have h := legalPack (G.A i) (G.symA i) (G.oneNew i)
  exact (coverage ⟨_,h.1⟩).mp h.2.1
omit [Fintype V] in
def label (i : V) := Classical.choose (G.packTag i)
omit [Fintype V] in
def blocks (i j : V) := mask (G.B i j)
omit [Fintype V] in
lemma label_eq (i : V) : tag (G.label i) = pack (G.A i) :=
  Classical.choose_spec (G.packTag i)
omit [Fintype V] in
lemma unpack (i : V) (a b : C) : fromTag (tag (G.label i)) a b = G.A i a b := by
  rw [G.label_eq]
  exact (legalPack _ (G.symA i) (G.oneNew i)).2.2.2 _ _
omit [Fintype V] in
theorem allowed : permits G.label G.blocks G.E := by
  constructor
  · intro i j
    apply compatible
    intro a b h1 h2 h3 h4
    rw [G.unpack] at h1 h2
    exact G.twoNew i j a b h1 h2 h3 h4
  intro i j k
  by_cases h : G.E i j k ≤ 0
  · apply h.trans
    unfold tri
    split <;> norm_num
  have hn : ∀ a, G.B i j a = true → G.B j k a = true → G.B k i a = true → False :=
    fun a u v z => h (G.threeNew i j k a u v z)
  unfold blocks
  rw [tripleOK _ _ _ hn, Int.cast_one]
  exact G.cap i j k

omit [Fintype V] in
def num (i j : V) : Nat := one (G.B i j 0) + one (G.B i j 1) + one (G.B i j 2)
def mass (x : ℝ) (z : V → ℝ) :=
  5/9*x^3 + 3*x^2 * av z (fun i => (weight (G.A i) : ℝ)/9) +
  3*x * av z (fun i => av z fun j => (G.num i j : ℝ)/3) + triple z G.E
def missing (z : V → ℝ) := av z fun i => 5-(weight (G.A i) : ℝ)
omit [Fintype V] in
lemma ctA (i : V) : (val (tag (G.label i)) : ℝ) = weight (G.A i) := by
  rw [G.label_eq,(legalPack _ (G.symA i) (G.oneNew i)).2.2.1]
  norm_cast
omit [Fintype V] in
lemma ctB (i j : V) : (size (G.blocks i j) : ℝ) = G.num i j := by
  unfold blocks num
  rw [countMask]
  norm_cast
omit [Fintype V] in
lemma ctLoss (i : V) : (loss (G.label i) : ℝ) = 5 - weight (G.A i) := by
  unfold loss
  rw [Int.cast_sub,G.ctA]; norm_num
lemma mass_eq (x : ℝ) (z : V → ℝ) :
    faces G.label G.blocks G.E x z = G.mass x z := by
  simp only [faces,mass,G.ctA,G.ctB]

/-- Shrink the new weights componentwise. The cyclic triple occupies
exactly 11/20 of the remaining mass unless every weight vanishes. -/
theorem shrink (x : ℝ) (z : V → ℝ) (hz : 0 ≤ z) (hx : 11/9 * total z ≤ x) :
    ∃ y : V → ℝ, 0 ≤ y ∧ y ≤ z ∧
      G.mass x z - 5/9*(x+total z)^3 + 4/27*(x-11/9*total z)^2 * G.missing z ≤
      G.mass (11/9*total y) y - 5/9*(20/9*total y)^3 := by
  simpa only [G.mass_eq,G.ctLoss,missing] using
    reduction G.label G.blocks G.E G.allowed G.cyc x z hz hx

theorem boundaryBound (x : ℝ) (z : V → ℝ) (hz : 0 ≤ z)
    (hx : 11/20 ≤ x) (hM : x + total z = 1)
    (U : ℝ) (hu : 5/9 ≤ U)
    (hupp : ∀ y : V → ℝ, 0 ≤ y → y ≤ z →
      G.mass (11/9*total y) y ≤ U*(20/9*total y)^3) :
    G.mass x z + 4/27*(x-11/9*(1-x))^2 * G.missing z ≤
      5/9 + (U-5/9)*(20/9*(1-x))^3 := by
  have h := bound G.label G.blocks G.E G.allowed G.cyc x z hz hx hM U hu
  simp only [G.mass_eq,G.ctLoss] at h
  exact h hupp
#print axioms allowed
#print axioms shrink
#print axioms boundaryBound
end Extension
end Braid
