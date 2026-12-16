import Extension
noncomputable section
namespace Braid
def nextC (a : C) : C := ⟨(a.val+1)%3, Nat.mod_lt _ (by decide)⟩
def rainbow (A : C → C → Bool) := A 0 1 && A 1 2 && A 2 0
def clear (A : C → C → Bool) (a b : C) : Bool :=
  if a == b then A a a && !(A a (nextC a)) else
    A a b && !(((a == 0 && b == 1) || (a == 1 && b == 0)) && rainbow A)
def cost (A : C → C → Bool) :=
  2*one (rainbow A) + one (A 0 0 && A 0 1) +
  one (A 1 1 && A 1 2) + one (A 2 2 && A 2 0)
theorem clears : ∀ A : C → C → Bool, sym A →
    sym (clear A) ∧ freeOne (clear A) ∧ weight A = weight (clear A) + cost A ∧
    ∀ a b, clear A a b = true → A a b = true := by
  unfold sym freeOne
  native_decide

/-- Links observed at representatives. Only two different old colours
are required to satisfy the two-new-vertex constraint before repair. -/
structure Raw (V : Type) where
  A : V → C → C → Bool
  B : V → V → C → Bool
  E : V → V → V → ℝ
  symA : ∀ i, sym (A i)
  symB : ∀ i j, B i j = B j i
  cyc : ∀ i j k, E i j k = E j k i
  cap : ∀ i j k, E i j k ≤ 1
  distinct : ∀ i j a b, a ≠ b → A i a b = true → A j a b = true →
    B i j a = true → B i j b = true → False
  threeNew : ∀ i j k a, B i j a = true → B j k a = true →
    B k i a = true → E i j k ≤ 0

namespace Raw
variable {V : Type} (G : Raw V)
def short (i j : V) (a : C) :=
  G.B i j a && !(clear (G.A i) a a && clear (G.A j) a a)
lemma shorter (i j : V) (a : C) (h : G.short i j a = true) : G.B i j a = true :=
  (Bool.and_eq_true _ _ |>.mp h).1
def clean : Extension V where
  A i := clear (G.A i)
  B := G.short
  E := G.E
  symA i := (clears _ (G.symA i)).1
  symB i j := by funext a; unfold short; rw [G.symB i j,Bool.and_comm (clear _ _ _)]
  cyc := G.cyc
  cap := G.cap
  oneNew i := (clears _ (G.symA i)).2.1
  twoNew i j := by
    intro a b h1 h2 h3 h4
    by_cases eq : a = b
    · subst b
      simp [short,h1,h2] at h3
    exact G.distinct i j a b eq ((clears _ (G.symA i)).2.2.2 _ _ h1)
      ((clears _ (G.symA j)).2.2.2 _ _ h2) (G.shorter i j a h3) (G.shorter i j b h4)
  threeNew i j k a h1 h2 h3 := G.threeNew i j k a (G.shorter _ _ _ h1)
    (G.shorter _ _ _ h2) (G.shorter _ _ _ h3)

variable [Fintype V]
def rawNum (i j : V) := one (G.B i j 0) + one (G.B i j 1) + one (G.B i j 2)
def observed (p x : ℝ) (z : V → ℝ) :=
  p*x^3 + 3*x^2 * av z (fun i => (weight (G.A i) : ℝ)/9) +
  3*x * av z (fun i => av z fun j => (G.rawNum i j : ℝ)/3) + triple z G.E
def repairs (p x : ℝ) (z : V → ℝ) :=
  (p-5/9)*x^3 + x^2/3 * av z (fun i => (cost (G.A i) : ℝ)) +
  x * av z (fun i => av z fun j => (G.rawNum i j : ℝ) - G.clean.num i j)
lemma accounting (p x : ℝ) (z : V → ℝ) :
    G.observed p x z = G.clean.mass x z + G.repairs p x z := by
  have he : G.clean.E = G.E := rfl
  have hw (i : V) : (weight (G.A i) : ℝ) = weight (G.clean.A i) + (cost (G.A i) : ℝ) := by
    change (weight (G.A i) : ℝ) = weight (clear _) + _
    exact_mod_cast (clears _ (G.symA i)).2.2.1
  unfold observed Extension.mass repairs
  simp only [hw,he,av_div,av_add,av_sub]
  ring
theorem repaired (p x : ℝ) (z : V → ℝ) (hz : 0 ≤ z)
    (hx : 11/20 ≤ x) (hM : x + total z = 1)
    (U : ℝ) (hu : 5/9 ≤ U)
    (hupp : ∀ y : V → ℝ, 0 ≤ y → y ≤ z →
      G.clean.mass (11/9*total y) y ≤ U*(20/9*total y)^3) :
    G.observed p x z + 4/27*(x-11/9*(1-x))^2 * G.clean.missing z ≤
      5/9 + (U-5/9)*(20/9*(1-x))^3 + G.repairs p x z := by
  rw [G.accounting]
  linarith only [G.clean.boundaryBound x z hz hx hM U hu hupp]
#print axioms clears
#print axioms accounting
#print axioms repaired
end Raw
end Braid
