import Budget
namespace Budget
noncomputable section
open Classical
variable {V : Type} [Fintype V] (w : V → ℝ)
variable (H : V → V → V → Bool) (G J : V → V → Bool)
def edgeMass (K : V → V → Bool) := avg w fun x => avg w fun y => ind (K x y)
def lost (x : V) := avg w fun z => ind (G x z && !J x z)
def blocks (x y : V) := avg w fun z => ind (H x y z && G x z && G y z)
def cheap (x y : V) (t : ℝ) : ℝ :=
  if G x y = false ∧ blocks w H G x y ≤ 2*t then 1 else 0

lemma coverLoss (pos : ∀ i, 0 ≤ w i)
    (ok : ∀ x y z, H x y z = true → J x y = true → J x z = true → J y z = false)
    (x y : V) (j : J x y = true) :
    blocks w H G x y ≤ lost w G J x + lost w G J y := by
  unfold blocks lost
  rw [←add w]
  apply mono w pos
  intro z
  have single : ∀ a b c d e : Bool, (a = true → d = true → e = false) →
      ind (a && b && c) ≤ ind (b && !d) + ind (c && !e) := by
    intro a b c d e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> norm_num [ind]
  exact single _ _ _ _ _ (fun t => ok x y z t j)

lemma editPoint (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ i j, G i j = G j i) (swap₁ : ∀ i j k, H i j k = H j i k)
    (ok : ∀ x y z, H x y z = true → J x y = true → J x z = true → J y z = false)
    (x y : V) :
    ind (J x y) + ind (G x y && !J x y) ≤ ind (G x y) +
      cheap w H G x y (lost w G J x) + cheap w H G y x (lost w G J y) := by
  have n : ∀ i j t, 0 ≤ cheap w H G i j t := by
    intro i j t; unfold cheap; split <;> norm_num
  by_cases q : G x y = false ∧ J x y = true
  · have h := coverLoss w H G J pos ok x y q.2
    have s : blocks w H G y x = blocks w H G x y := by
      unfold blocks
      congr 1
      funext z
      rw [swap₁ y x z,Bool.and_assoc,Bool.and_comm (G y z),←Bool.and_assoc]
    simp only [q.1,q.2,ind,Bool.false_and, Bool.false_eq_true,if_false,if_true]
    by_cases t : blocks w H G x y ≤ 2 * lost w G J x
    · have e : cheap w H G x y (lost w G J x) = 1 := if_pos ⟨q.1,t⟩
      linarith [n y x (lost w G J y)]
    · have e : cheap w H G y x (lost w G J y) = 1 :=
        if_pos ⟨(sym y x).trans q.1, by linarith⟩
      linarith [n x y (lost w G J x)]
  · have h : ind (J x y) + ind (G x y && !J x y) ≤ ind (G x y) := by
      revert q
      cases G x y <;> cases J x y <;> norm_num [ind]
    linarith [n x y (lost w G J x), n y x (lost w G J y)]

theorem editBound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ i j, G i j = G j i) (swap₁ : ∀ i j k, H i j k = H j i k)
    (ok : ∀ x y z, H x y z = true → J x y = true → J x z = true → J y z = false)
    (C e : ℝ) (tail : ∀ i t, 0 ≤ t →
      avg w (fun j => cheap w H G i j t) ≤ C*t+e) :
    edgeMass w J ≤ edgeMass w G + (2*C-1)*avg w (lost w G J) + 2*e := by
  have nn : ∀ i, 0 ≤ lost w G J i := by
    intro i
    have m : ∀ b : Bool, 0 ≤ ind b := by intro b; cases b <;> norm_num [ind]
    have h := mono w pos (f := fun _ => 0) (g := fun z => ind (G i z && !J i z))
      (fun _ => m _)
    rwa [const w hw] at h
  have h := mono w pos fun i => mono w pos fun j => editPoint w H G J pos sym swap₁ ok i j
  have g := mono w pos fun i => tail i _ (nn i)
  have r := swap w (fun i j => cheap w H G i j (lost w G J i))
  simp only [add w] at h
  rw [←r] at h
  simp only [add w,scale w,const w hw] at g
  unfold edgeMass lost at *
  linarith only [h,g]

#print axioms editBound
end
end Budget
