import Std
namespace Dense
variable {V W : Type}

def Free (E : V → V → V → Prop) : Prop :=
  ∀ a b c d, E a b c → E a b d → E a c d → E b c d → False

/-- Pullbacks include repeated samples, clones and induced subgraphs. -/
theorem pullback (E : V → V → V → Prop) (f : W → V) (h : Free E) :
    Free (fun i j k => E (f i) (f j) (f k)) := by
  intro a b c d
  exact h (f a) (f b) (f c) (f d)

def sum (l : List V) (f : V → Int) : Int :=
  (l.map f).sum

def form (l : List V) (f : V → V → V → Int) (x : V → Int) : Int :=
  sum l fun i => sum l fun j => sum l fun k => x i * x j * x k * f i j k

/-- The kernel f is the edge indicator minus the extremal density,
after positive rescaling. This lemma states the finite restriction principle. -/
theorem filter (l : List V) (f : V → V → V → Int) (x : V → Int)
    (hx : ∀ i, 0 ≤ x i)
    (extremal : ∀ w : V → Int, (∀ i, 0 ≤ w i) → form l f w ≤ 0)
    (choose : W → V → Bool) (roots : List W) (β : W → Int)
    (nonneg : ∀ r, 0 ≤ β r) :
    sum roots (fun r => β r * form l f (fun i => if choose r i then x i else 0)) ≤ 0 := by
  induction roots with
  | nil => simp [sum]
  | cons r rs ih =>
    have hr := extremal (fun i => if choose r i then x i else 0)
      (by intro i; dsimp only; split; exact hx i; exact Int.le_refl 0)
    have ht := Int.mul_nonpos_of_nonneg_of_nonpos (nonneg r) hr
    simp only [sum, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- After clearing rational denominators in a cubic perturbation, the two
opposite directions have the form t*(t*a+b)+c and t*(t*(-a)+b)-c. -/
theorem leading (a b c t₀ : Int)
    (h : ∀ t : Int, t₀ ≤ t → t * (t*a+b) + c ≤ 0) : a ≤ 0 := by
  apply Classical.byContradiction
  intro bad
  let t := max t₀ (max (1-b) (max 1 (1-c)))
  have ht : t₀ ≤ t := by unfold t; omega
  have pos : 0 ≤ t := by unfold t; omega
  have low : 1 ≤ t*a+b := by
    have k := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) pos
    rw [Int.mul_one] at k
    have lt : 1-b ≤ t := by unfold t; omega
    omega
  have k := Int.mul_le_mul_of_nonneg_left low pos
  rw [Int.mul_one] at k
  have k' := h t ht
  have lt : 1-c ≤ t := by unfold t; omega
  omega

theorem twoSided (a b c t₀ : Int)
    (hp : ∀ t : Int, t₀ ≤ t → t * (t*a+b) + c ≤ 0)
    (hm : ∀ t : Int, t₀ ≤ t → t * (t*(-a)+b) - c ≤ 0) :
    a = 0 ∧ b ≤ 0 := by
  have h₁ := leading a b c t₀ hp
  have h₂ := leading (-a) b (-c) t₀ (by
    intro t ht
    rw [← Int.sub_eq_add_neg]
    exact hm t ht)
  have ha : a = 0 := by omega
  subst a
  let t := max t₀ 1
  have ht : t₀ ≤ t := by unfold t; omega
  have h₃ := hp t ht
  have h₄ := hm t ht
  simp only [Int.neg_zero, Int.mul_zero, Int.zero_add] at h₃ h₄
  have k : t*b ≤ t*0 := by rw [Int.mul_zero]; omega
  exact ⟨rfl, Int.le_of_mul_le_mul_left k (by unfold t; omega)⟩

/-- An integer dual witness rules out every bounded signed linear correction.
The list contains aggregated residual coefficients and chosen corrections. -/
theorem obstruction (s : List (Int × Int)) (T : Int)
    (cap : ∀ p ∈ s, -T ≤ p.2 ∧ p.2 ≤ T) :
    - (T * sum s (fun p => max p.1 (-p.1))) ≤ sum s (fun p => p.1 * p.2) := by
  induction s with
  | nil => simp [sum]
  | cons p s ih =>
    have hs := ih (fun q hq => cap q (by simp [hq]))
    have hx := cap p (by simp)
    have h : -(T * max p.1 (-p.1)) ≤ p.1*p.2 := by
      by_cases hp : 0 ≤ p.1
      · rw [show max p.1 (-p.1) = p.1 by omega, Int.mul_comm T, ← Int.mul_neg]
        exact Int.mul_le_mul_of_nonneg_left hx.1 hp
      · rw [show max p.1 (-p.1) = -p.1 by omega, Int.mul_neg, Int.neg_neg, Int.mul_comm T]
        have r := Int.mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ -p.1 by omega)
        simp only [Int.neg_mul] at r
        omega
    simp only [sum, List.map_cons, List.sum_cons, Int.mul_add] at hs ⊢
    omega
#print axioms pullback
#print axioms filter
#print axioms twoSided
#print axioms obstruction
end Dense

namespace Dense
variable {V : Type}
theorem positiveRow (rows : List V) (w cost corr : V → Int)
    (nonneg : ∀ i ∈ rows, 0 ≤ w i)
    (strict : 0 < sum rows (fun i => w i * cost i))
    (cancel : sum rows (fun i => w i * corr i) = 0) :
    ∃ i ∈ rows, 0 < cost i + corr i := by
  apply Classical.byContradiction
  intro hn
  have all : ∀ i ∈ rows, cost i + corr i ≤ 0 := by
    intro i hi
    have h : ¬ 0 < cost i + corr i := fun hp => hn ⟨i,hi,hp⟩
    omega
  have agg : sum rows (fun i => w i * cost i) + sum rows (fun i => w i * corr i) ≤ 0 := by
    clear hn strict cancel
    induction rows with
    | nil => simp [sum]
    | cons i rows ih =>
      have h := ih (fun j hj => nonneg j (by simp [hj])) (fun j hj => all j (by simp [hj]))
      have k := Int.mul_nonpos_of_nonneg_of_nonpos (nonneg i (by simp)) (all i (by simp))
      rw [Int.mul_add] at k
      simp only [sum, List.map_cons, List.sum_cons] at h ⊢
      omega
  omega
#print axioms positiveRow
end Dense
