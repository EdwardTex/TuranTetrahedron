import Anchors

namespace Budget
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} (H : V → V → V → Bool) (f : V → Fin 3) (a : Fin 3 → V)

/-- Every row comes directly from one of three links. Both directions are allowed. -/
def raw (x y : V) := !(H x (a (f x)) y)
def wedge (x y z : V) := raw H f a x y && raw H f a x z
def overlap (x y z : V) :=
  if f x = f y ∧ f x = f z then ind (raw H f a x y)
  else ind (wedge H f a x y z && wedge H f a y z x)
def score (x y z : V) :=
  ind (wedge H f a x y z) * (1 - ind (H x y z)) - overlap H f a x y z

lemma unionBound (h i j k : Bool) :
    ind h + (ind i * (1-ind h) - ind (i && j)) +
      (ind j * (1-ind h) - ind (j && k)) +
      (ind k * (1-ind h) - ind (k && i)) ≤ 1 := by
  cases h <;> cases i <;> cases j <;> cases k <;> norm_num [ind]

lemma inside (h i j k : Bool)
    (forbid : i = false → j = false → k = false → h = false) :
    ind h + (ind (i && k) * (1-ind h) - ind i) +
      (ind (j && i) * (1-ind h) - ind j) +
      (ind (k && j) * (1-ind h) - ind k) + 1 ≤ 1 := by
  cases h <;> cases i <;> cases j <;> cases k <;> norm_num [ind] at *

lemma rawLocal (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H) (x y z : V) :
    ind (H x y z) + score H f a x y z + score H f a y z x +
      score H f a z x y + same f x y * same f x z ≤ 1 := by
  unfold score overlap
  rw [←cyc y z x,←cyc x y z]
  by_cases t : f x = f y ∧ f x = f z
  · have r := t.1.symm.trans t.2
    have sym : ∀ i j, f i = f j → raw H f a j i = raw H f a i j := by
      intro i j h; unfold raw; rw [flip, h]
    have h : raw H f a x y = false → raw H f a y z = false →
        raw H f a z x = false → H x y z = false := by
      simp [raw]
      intro u v w
      rw [←t.1,flip,cyc] at v
      rw [←t.2,flip] at w
      exact free x _ y z u w v
    simp only [if_pos t,if_pos (And.intro r t.1.symm),if_pos (And.intro t.2.symm r.symm),
      wedge,sym x y t.1,sym y z r,sym z x t.2.symm,same,if_pos t.1,if_pos t.2,one_mul]
    exact inside _ _ _ _ h
  · have u : ¬(f y = f z ∧ f y = f x) :=
      fun h => t ⟨h.2.symm,h.2.symm.trans h.1⟩
    have v : ¬(f z = f x ∧ f z = f y) :=
      fun h => t ⟨h.1.symm.trans h.2,h.1.symm⟩
    have zero : same f x y * same f x z = 0 := by
      by_cases e : f x = f y
      · simp [same,show f x ≠ f z from fun p => t ⟨e,p⟩]
      · simp [same,e]
    simp only [if_neg t,if_neg u,if_neg v,zero,add_zero]
    exact unionBound _ _ _ _

variable [Fintype V] (w : V → ℝ)
theorem rawBound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H) :
    tri w (fun x y z => ind (H x y z)) + 3 * tri w (score H f a) +
    avg w (fun x => (cell w f x)^2) ≤ 1 := by
  let S := score H f a
  have t : tri w (fun x y z => ind (H x y z) + S x y z + S y z x + S z x y +
      same f x y * same f x z) ≤ tri w (fun _ _ _ => 1) :=
    mono w pos fun x => mono w pos fun y => mono w pos fun z =>
      rawLocal H f a cyc flip free x y z
  have h := rotate w S
  have h' := rotate w (fun x y z => S y z x)
  unfold tri at t h h' ⊢
  simp only [add w,const w hw] at t
  rw [h',h] at t
  have b : ∀ i, avg w (fun y => avg w fun z => same f i y * same f i z) =
      (cell w f i)^2 := fun i => squareAvg w (same f i)
  simp_rw [b] at t
  unfold S at t
  linarith only [t]

theorem rawCriterion (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (cyc : ∀ i j k, H i j k = H j k i)
    (flip : ∀ i j k, H i j k = H k j i) (free : Free H)
    (ε : ℝ) (h : 1/9 - ε ≤ tri w (score H f a)) :
    tri w (fun x y z => ind (H x y z)) ≤ 5/9 + 3*ε := by
  have t : ∀ i, 2/3*cell w f i + (-1/9) ≤ (cell w f i)^2 :=
    fun i => by nlinarith [sq_nonneg (cell w f i - 1/3)]
  have u := mono w pos t
  simp only [add w,scale w,const w hw] at u
  linarith only [u,cell_lower w f hw,rawBound H f a w hw pos cyc flip free,h]
#print axioms rawBound
#print axioms rawCriterion
end
end Budget
