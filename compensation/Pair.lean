import Anchors
namespace Budget
noncomputable section
set_option maxHeartbeats 2400000

def bothOutside (u v b c : Bool) := !u && !v && b && c
def bitN (b : Bool) : ℕ := if b then 1 else 0

-- A,B,C are the links of the anchors at xy. i,j,k and l,m,n are
-- the two extension masks in opposite-edge order.
lemma maskCount : ∀ A B C i j k l m n : Bool,
    (i = true → j = true → k = false) →
    (l = true → m = true → n = false) →
    (i = true → l = true → B = true → C = false) →
    (j = true → m = true → C = true → A = false) →
    (k = true → n = true → A = true → B = false) →
    bitN A + bitN B + bitN C + bitN (i && l) + bitN (j && m) + bitN (k && n) ≤
    3 + bitN (bothOutside i l B C) + bitN (bothOutside j m C A) +
      bitN (bothOutside k n A B) := by decide

lemma castBit (b : Bool) : (bitN b : ℝ) = ind b := by cases b <;> norm_num [ind,bitN]
lemma castAnd (u v : Bool) : (bitN (u && v) : ℝ) = ind u * ind v := by
  cases u <;> cases v <;> norm_num [ind,bitN]

variable {V : Type} (H : V → V → V → Bool)
def outside (b c x y : V) :=
  ind (bothOutside (H b c x) (H b c y) (H b x y) (H c x y))

lemma pairLocal (cyc : ∀ i j k, H i j k = H j k i) (flip : ∀ i j k, H i j k = H k j i) (free : Free H)
    (a b c x y : V) (edge : H a b c = true) :
    ind (H a x y) + ind (H b x y) + ind (H c x y) +
      ind (H b c x) * ind (H b c y) + ind (H c a x) * ind (H c a y) +
      ind (H a b x) * ind (H a b y) ≤
    3 + outside H b c x y + outside H c a x y + outside H a b x y := by
  have ht : ∀ z, H b c z = true → H c a z = true → H a b z = false := by
    intro z i j
    have u := free b c a z (by rwa [← cyc a b c]) i j
    rw [flip,cyc] at u
    exact u
  have forbid : ∀ r s, H r s x = true → H r s y = true → H r x y = true →
      H s x y = false := by
    intro r s h g u
    cases v : H s x y
    · rfl
    · have t := free r s x y h g v
      rw [u] at t
      contradiction
  have q := maskCount _ _ _ _ _ _ _ _ _ (ht x) (ht y)
    (forbid b c) (forbid c a) (forbid a b)
  have e := Nat.cast_le (α := ℝ) |>.mpr q
  simp only [Nat.cast_add,Nat.cast_ofNat,castAnd] at e
  simp only [castBit] at e
  exact e

variable [Fintype V] (w : V → ℝ)
def pairScore (b c : V) :=
  (avg w (fun x => ind (H b c x)))^2 - avg w (fun x => avg w (outside H b c x))

theorem faceBound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (cyc : ∀ i j k, H i j k = H j k i) (flip : ∀ i j k, H i j k = H k j i) (free : Free H)
    (a b c : V) (edge : H a b c = true)
    (p : ℝ) (deg : ∀ i, p ≤ avg w (fun x => avg w fun y => ind (H i x y))) :
    3*p + pairScore H w b c + pairScore H w c a + pairScore H w a b ≤ 3 := by
  have h := mono w pos fun x => mono w pos fun y => pairLocal H cyc flip free a b c x y edge
  simp only [add w,const w hw] at h
  have t : ∀ r s, avg w (fun x => avg w fun y => ind (H r s x) * ind (H r s y)) =
      (avg w (fun x => ind (H r s x)))^2 := fun r s => squareAvg w (fun x => ind (H r s x))
  rw [t,t,t] at h
  unfold pairScore
  linarith only [deg a,deg b,deg c,h]
#print axioms faceBound
end
end Budget
