import Anchors
namespace Budget
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} (H : V → V → V → Bool) (a : Fin 3 → V) (f : V → Fin 3)

def supported (x : V) : Prop :=
  ∀ j, j ≠ f x → H (a (f x)) (a j) x = true
open Classical in
def miss (x : V) : ℝ := if supported H a f x then 0 else 1
def links (x y : V) :=
  ind (H (a 0) x y) + ind (H (a 1) x y) + ind (H (a 2) x y)
open Classical in
def exception (x y : V) : ℝ :=
  if supported H a f x ∧ supported H a f y ∧ f x = f y ∧ 2 ≤ links H a x y then 1 else 0

lemma threeBits (b : Fin 3 → Bool) :
    let t := ind (b 0) + ind (b 1) + ind (b 2)
    t ≤ 3 ∧ (2 < t → ∀ i, b i = true) ∧ (t < 2 → t ≤ 1) := by
  dsimp
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have all : b 0 = true → b 1 = true → b 2 = true → ∀ i, b i = true := by
    intro x y z i
    rcases h i with rfl | rfl | rfl <;> assumption
  cases h₀ : b 0 <;> cases h₁ : b 1 <;> cases h₂ : b 2 <;>
    norm_num [ind]; exact all h₀ h₁ h₂

lemma pivotLocal (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H) (x y : V) :
    links H a x y + same f x y ≤ 2 + exception H a f x y +
      2 * miss H a f x + 2 * miss H a f y := by
  classical
  have b : links H a x y ≤ 3 ∧
      (2 < links H a x y → ∀ i, H (a i) x y = true) ∧
      (links H a x y < 2 → links H a x y ≤ 1) :=
    threeBits (fun i => H (a i) x y)
  have s : same f x y ≤ 1 := by unfold same; split <;> norm_num
  have nn : 0 ≤ miss H a f y := by unfold miss; split <;> norm_num
  by_cases u : supported H a f x
  · by_cases v : supported H a f y
    · have t : links H a x y ≤ 2 := by
        by_contra! gt
        obtain ⟨i,j,hi,hj,hij⟩ : ∃ i j, i = f x ∧ j ≠ i ∧ (f x = f y ∨ j = f y) := by
          by_cases e : f x = f y
          · have ex : ∀ k : Fin 3, ∃ j, j ≠ k := by decide
            obtain ⟨j,h⟩ := ex (f x)
            exact ⟨_,j,rfl,h,Or.inl e⟩
          · exact ⟨_,_,rfl,Ne.symm e,Or.inr rfl⟩
        subst i
        have g : H (a (f x)) (a j) y = true := by
          rcases hij with e | e
          · rw [e]; exact v j (e ▸ hj)
          · subst j
            rw [flip,cyc]
            exact v _ (Ne.symm hj)
        have k := free _ _ _ _ (u j hj) g (b.2.1 gt j)
        rw [b.2.1 gt] at k
        contradiction
      by_cases e : f x = f y
      · by_cases h : 2 ≤ links H a x y
        · simp only [miss,exception,same,if_pos u,if_pos v,if_pos e,
            if_pos (And.intro u (And.intro v (And.intro e h)))]
          linarith
        · simp [miss,exception,same,u,v,e,h]
          linarith [b.2.2 (lt_of_not_ge h)]
      · simp [miss,exception,same,u,v,e,t]
    · simp only [exception,miss,if_pos u,if_neg v,if_neg (show
        ¬(supported H a f x ∧ supported H a f y ∧ f x = f y ∧ 2 ≤ links H a x y)
        from fun h => v h.2.1)]
      linarith [b.1]
  · have z : miss H a f x = 1 := if_neg u
    have o : exception H a f x y = 0 := if_neg (fun h => u h.1)
    linarith [b.1]

variable [Fintype V] (w : V → ℝ)
def linkDegree (v : V) := avg w fun x => avg w fun y => ind (H v x y)

theorem pivotBound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H)
    (p : ℝ) (deg : ∀ i, p ≤ linkDegree H w (a i)) :
    p ≤ 5/9 + (avg w (fun x => avg w (exception H a f x)) +
      4 * avg w (miss H a f)) / 3 := by
  have t := mono w pos fun x => mono w pos fun y => pivotLocal H a f cyc flip free x y
  have h := cell_lower w f hw
  unfold cell at h
  unfold linkDegree at deg
  simp only [links,add w,const w hw,scale w] at t
  linarith only [t,h,deg 0,deg 1,deg 2]
#print axioms pivotBound
end
end Budget
