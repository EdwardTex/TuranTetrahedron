import Budget

namespace Budget
noncomputable section
open Finset
variable {V : Type} [Fintype V]
variable (w : V → ℝ) (D : V → V → Dir) (H : V → V → V → Bool)

/-- The centre of the charged triple is x. Both orders of a mixed pair
    receive half the weight. -/
def cross (x : V) := avg w fun z => avg w fun u =>
  (3/2 * (o (D x z)*m (D x u) + m (D x z)*o (D x u)) * (1-ind (H x z u))
    - 3 * o (D x z)*o (D x u)*ind (H x z u))

/-- The proposed fourth position can depend on all three other positions. -/
def paid (Y : V → V → V → V) (x : V) := avg w fun z => avg w fun u =>
  let y := Y x z u
  m (D x z)*m (D x u) *
    ind (H x y z && H x y u && H y z u)

def Free : Prop := ∀ x y z u, H x y z = true → H x y u = true →
    H y z u = true → H x z u = false

variable (Y : V → V → V → V)
lemma pay_row (pos : ∀ i, 0 ≤ w i) (free : Free H) (x : V) :
    cross w D H x + paid w D H Y x ≤ row w D H x + (s w D x)^2 := by
  have h := productAvg w (fun i => m (D x i)) 1
  simp only [one_mul] at h
  unfold s row cross paid
  rw [← h, ← add, ← add]
  apply mono w pos
  intro z
  rw [← add, ← add]
  apply mono w pos
  intro u
  let y := Y x z u
  have p : 0 ≤ m (D x z)*m (D x u) := by
    unfold m; split <;> split <;> norm_num
  have t : ind (H x y z && H x y u && H y z u) ≤ 1-ind (H x z u) := by
    cases e : (H x y z && H x y u && H y z u) with
    | false => cases H x z u <;> norm_num [ind]
    | true =>
      simp only [Bool.and_eq_true] at e
      rw [free x y z u e.1.1 e.1.2 e.2]
      norm_num [ind]
  have v := mul_le_mul_of_nonneg_left t p
  unfold gain
  dsimp only [y] at v ⊢
  linarith only [v]

theorem reverse_bound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (free : Free H) :
    tri w (fun x y z => ind (H x y z)) +
      avg w (fun x => 3*(q w D x)^2 + cross w D H x + paid w D H Y x) ≤ 1 := by
  have a := compensation w D H hw pos sym cyc
  have b := mass w D sym hw
  have t : ∀ x, 3*(q w D x)^2 + cross w D H x + paid w D H Y x ≤
      row w D H x + (3*(q w D x - 1/3)^2 + (s w D x - 1/3)^2) +
      2*q w D x + 2/3*s w D x + (-4/9) := by
    intro x
    linarith only [pay_row w D H Y pos free x]
  have v := mono w pos t
  simp only [add w,scale w,const w hw] at a v ⊢
  linarith only [a,b,v]

theorem reverse_criterion (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ x y, D y x = rev (D x y)) (cyc : ∀ x y z, H x y z = H y z x)
    (free : Free H)
    (enough : 4/9 ≤ avg w (fun x =>
        3*(q w D x)^2 + cross w D H x + paid w D H Y x)) :
    tri w (fun x y z => ind (H x y z)) ≤ 5/9 := by
  linarith only [reverse_bound w D H Y hw pos sym cyc free,enough]

#print axioms pay_row
#print axioms reverse_bound
#print axioms reverse_criterion
end
end Budget
