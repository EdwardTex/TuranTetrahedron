import Pair
namespace Budget
noncomputable section
set_option maxHeartbeats 4000000

def fullMask (i j k : Bool) := i && j && k
def richMask (i j k : Bool) := (i && j) || (j && k) || (k && i)

-- No assumption on the triple of anchors. A loss is possible only when
-- one position sees three anchor pairs and the other sees at least two.
lemma witnessCount : ∀ A B C i j k l m n : Bool,
    (i = true → l = true → B = true → C = false) →
    (j = true → m = true → C = true → A = false) →
    (k = true → n = true → A = true → B = false) →
    bitN A + bitN B + bitN C + bitN (i && l) + bitN (j && m) + bitN (k && n) +
      bitN (fullMask i j k && fullMask l m n) ≤
    3 + bitN (bothOutside i l B C) + bitN (bothOutside j m C A) +
      bitN (bothOutside k n A B) +
      bitN (fullMask i j k && richMask l m n) + bitN (richMask i j k && fullMask l m n) := by
  decide

variable {V : Type} (H : V → V → V → Bool)
def witness (a b c x : V) :=
  ind (fullMask (H b c x) (H c a x) (H a b x))
def rich (a b c x : V) :=
  ind (richMask (H b c x) (H c a x) (H a b x))

lemma witnessLocal (free : Free H)
    (a b c x y : V) :
    ind (H a x y) + ind (H b x y) + ind (H c x y) +
      ind (H b c x) * ind (H b c y) + ind (H c a x) * ind (H c a y) +
      ind (H a b x) * ind (H a b y) + witness H a b c x * witness H a b c y ≤
    3 + outside H b c x y + outside H c a x y + outside H a b x y +
    witness H a b c x * rich H a b c y + rich H a b c x * witness H a b c y := by
  have forbid : ∀ r s, H r s x = true → H r s y = true → H r x y = true →
      H s x y = false := by
    intro r s h g u
    cases v : H s x y
    · rfl
    · have t := free r s x y h g v
      rw [u] at t
      contradiction
  have q := witnessCount _ _ _ _ _ _ _ _ _
    (forbid b c) (forbid c a) (forbid a b)
  have e := Nat.cast_le (α := ℝ) |>.mpr q
  simp only [Nat.cast_add,Nat.cast_ofNat,castAnd] at e
  simp only [castBit] at e
  exact e

variable [Fintype V] (w : V → ℝ)

lemma offDiag (u v : V → ℝ) :
    avg w (fun x => avg w fun y => u x * v y) = avg w u * avg w v := by
  simp only [scale w]
  simp_rw [show ∀ x, u x * avg w v = avg w v * u x from fun _ => mul_comm _ _]
  rw [scale,mul_comm]

theorem tripleBound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i) (free : Free H)
    (a b c : V) (p : ℝ)
    (deg : ∀ i, p ≤ avg w (fun x => avg w fun y => ind (H i x y))) :
    3*p + pairScore H w b c + pairScore H w c a + pairScore H w a b ≤
      3 + 2 * avg w (witness H a b c) * avg w (rich H a b c) - (avg w (witness H a b c))^2 := by
  have h := mono w pos fun x => mono w pos fun y => witnessLocal H free a b c x y
  simp only [add w,const w hw] at h
  have t : ∀ r s, avg w (fun x => avg w fun y => ind (H r s x) * ind (H r s y)) =
      (avg w (fun x => ind (H r s x)))^2 := fun r s => squareAvg w (fun x => ind (H r s x))
  rw [t,t,t,offDiag,offDiag,offDiag] at h
  unfold pairScore
  linarith only [deg a,deg b,deg c,h]

theorem triangleMass (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i) (free : Free H)
    (a b c : V) (γ ε : ℝ)
    (deg : ∀ i, 5/9 + γ ≤ avg w (fun x => avg w fun y => ind (H i x y)))
    (strong : 4/3 - ε ≤ pairScore H w b c + pairScore H w c a + pairScore H w a b) :
    3*γ - ε ≤ 2 * avg w (witness H a b c) - (avg w (witness H a b c))^2 := by
  have k : ∀ u : Bool, 0 ≤ ind u ∧ ind u ≤ 1 := by intro u; cases u <;> norm_num [ind]
  have q : 0 ≤ avg w (witness H a b c) := by
    have h := mono w pos (f := fun _ => 0) (g := witness H a b c) fun _ => (k _).1
    rwa [const w hw] at h
  have r : avg w (rich H a b c) ≤ 1 := by
    have h := mono w pos (f := rich H a b c) (g := fun _ => 1) fun _ => (k _).2
    rwa [const w hw] at h
  linarith only [tripleBound H w hw pos free a b c _ deg,strong,mul_le_mul_of_nonneg_left r q]
#print axioms tripleBound
#print axioms triangleMass
end
end Budget
