import Reverse
import Mathlib.Data.Fintype.BigOperators
namespace Budget
open Finset Dir
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V]
variable (w : V → ℝ) (D : V → V → Dir) (H : V → V → V → Bool)
variable (f : V → Fin 3) (a : Fin 3 → V)
def same (x z : V) : ℝ := if f x = f z then 1 else 0
def gap (x z : V) : ℝ :=
  if D x z ≠ out ∧ H x (a (f x)) z = false then 1 else 0
def g (x z : V) := gap D H f a x z + gap D H f a z x
def star (x y z : V) := o (D x y)*o (D x z)
def cell (x : V) := avg w (same f x)
def errorMass := avg w fun x => avg w (gap D H f a x)

omit [Fintype V] in
lemma localCount (sym : ∀ i j, D j i = rev (D i j))
    (cyc : ∀ i j k, H i j k = H j k i) (flip : ∀ i j k, H i j k = H k j i)
    (free : Free H) (clean : ∀ i j k, D i j = out → D i k = out → H i j k = false)
    (hit : ∀ i, D i (a (f i)) = out) (x y z : V) :
    ind (H x y z) + star D x y z + star D y z x + star D z x y +
      same f x y * same f x z ≤ 1 + g D H f a x y + g D H f a y z + g D H f a z x := by
  have nn : ∀ i j, 0 ≤ gap D H f a i j := by
    intro i j; unfold gap; split <;> norm_num
  have gn : ∀ i j, 0 ≤ g D H f a i j := fun i j => add_nonneg (nn i j) (nn j i)
  have s : ind (H x y z) + star D x y z + star D y z x + star D z x y ≤ 1 := by
    have u := clean x y z
    have v := clean y z x
    have t := clean z x y
    rw [←cyc x y z] at v
    rw [←cyc y z x, ←cyc x y z] at t
    unfold star
    simp only [sym x y, sym y z, sym z x] at u v t ⊢
    cases h : H x y z <;> cases j : D x y <;> cases k : D y z <;> cases l : D z x <;>
      simp [j,k,l,h,ind,o,rev,reduceCtorEq] at u v t ⊢
  have pair : ∀ i j, f i = f j → g D H f a i j < 1 →
      H i (a (f i)) j = true ∧ D i j ≠ out := by
    intro i j eq h
    have L : gap D H f a i j < 1 := by unfold g at h; linarith [nn j i]
    have R : gap D H f a j i < 1 := by unfold g at h; linarith [nn i j]
    have t : H i (a (f i)) j = true := by
      cases hh : H i (a (f i)) j
      case true => rfl
      by_cases outij : D i j = out
      · have back : D j i ≠ out := by rw [sym i j,outij]; decide
        have z' : H j (a (f j)) i = false := by rw [flip,←eq,hh]
        simp [gap,back,z'] at R
      · simp [gap,outij,hh] at L
    exact ⟨t,fun bad => by have k := clean i _ j (hit i) bad; simp [t] at k⟩
  have u := gn x y
  have v := gn y z
  have t := gn z x
  by_cases p : f x = f y
  · by_cases r : f x = f z
    · simp only [same,if_pos p,if_pos r,one_mul]
      by_cases e : g D H f a x y + g D H f a y z + g D H f a z x < 1
      · obtain ⟨a1,a2⟩ := pair x y p (by linarith)
        obtain ⟨b1,b2⟩ := pair y z (p.symm.trans r) (by linarith)
        obtain ⟨c1,c2⟩ := pair z x r.symm (by linarith)
        rw [←p,flip,cyc] at b1
        rw [←r,flip] at c1
        have k := free x _ y z a1 c1 b1
        simp [k,ind,star,o,a2,b2,c2]; linarith
      · linarith
    · simp only [same,if_neg r,mul_zero]; linarith
  · simp only [same,if_neg p,zero_mul]; linarith
lemma squareAvg (r : V → ℝ) :
    avg w (fun y => avg w fun z => r y * r z) = (avg w r)^2 := by
  have h := productAvg w r 1
  simp only [one_mul] at h
  exact h

theorem anchor_bound (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ i j, D j i = rev (D i j))
    (cyc : ∀ i j k, H i j k = H j k i) (flip : ∀ i j k, H i j k = H k j i)
    (free : Free H) (clean : ∀ i j k, D i j = out → D i k = out → H i j k = false)
    (hit : ∀ i, D i (a (f i)) = out) :
    tri w (fun x y z => ind (H x y z)) +
    3*avg w (fun x => (q w D x)^2) + avg w (fun x => (cell w f x)^2) ≤
      1 + 6*errorMass w D H f a := by
  let S := star D
  let G := fun x y (_ : V) => g D H f a x y
  have t : tri w (fun x y z => ind (H x y z) + S x y z + S y z x + S z x y +
      same f x y * same f x z) ≤
      tri w (fun x y z => 1 + G x y z + G y z x + G z x y) :=
    mono w pos fun x => mono w pos fun y => mono w pos fun z =>
      localCount D H f a sym cyc flip free clean hit x y z
  have hS := rotate w S
  have hS' := rotate w (fun x y z => S y z x)
  have hG := rotate w G
  have hG' := rotate w (fun x y z => G y z x)
  unfold tri at t hS hS' hG hG' ⊢
  simp only [add w] at t
  rw [hS',hS,hG',hG] at t
  have e : ∀ i, avg w (fun y => avg w fun z => S i y z) = (q w D i)^2 :=
    fun i => squareAvg w fun y => o (D i y)
  have b : ∀ i, avg w (fun y => avg w fun z => same f i y * same f i z) =
      (cell w f i)^2 := fun i => squareAvg w (same f i)
  simp_rw [e,b] at t
  unfold G g at t
  simp only [const w hw, add w] at t
  have r := swap w (gap D H f a)
  unfold errorMass
  linarith only [t,r]

theorem three_anchors (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ i j, D j i = rev (D i j))
    (cyc : ∀ i j k, H i j k = H j k i) (flip : ∀ i j k, H i j k = H k j i)
    (free : Free H) (clean : ∀ i j k, D i j = out → D i k = out → H i j k = false)
    (hit : ∀ i, D i (a (f i)) = out) :
    tri w (fun x y z => ind (H x y z)) +
      2*(avg w (q w D)-1/3) + 2/3*(avg w (cell w f)-1/3) ≤
        5/9 + 6*errorMass w D H f a := by
  have tangent : ∀ r : V → ℝ, 2/3*avg w r + (-1/9) ≤ avg w (fun i => (r i)^2) := by
    intro r
    have t : ∀ i, 2/3*r i + (-1/9) ≤ (r i)^2 :=
      fun i => by nlinarith [sq_nonneg (r i-1/3)]
    have u := mono w pos t
    simp only [add w,scale w,const w hw] at u
    exact u
  linarith only [anchor_bound w D H f a hw pos sym cyc flip free clean hit,
    tangent (q w D), tangent (cell w f)]

lemma cell_lower (hw : ∑ i, w i = 1) : 1/3 ≤ avg w (cell w f) := by
  let P := fun (k : Fin 3) (x : V) => if k = f x then (1 : ℝ) else 0
  let r := fun k => avg w (P k)
  have h : ∀ x : V, ∑ k : Fin 3, P k x = 1 := by
    intro x
    simp [P]
  have mass1 : ∑ k : Fin 3, r k = 1 := by
    unfold r avg
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,h,mul_one]
    exact hw
  have mass2 : ∑ k : Fin 3, (r k)^2 = avg w (cell w f) := by
    have e : ∀ k, (r k)^2 = ∑ x, w x * (r k * P k x) := by
      intro k
      change _ = avg w (fun x => r k * P k x)
      rw [scale,pow_two]
    simp_rw [e]
    rw [sum_comm]
    unfold avg
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    have j : ∑ k : Fin 3, r k * P k x = r (f x) := by simp [P]
    rw [j]
    rfl
  have s := sum_le_sum (s:= (univ : Finset (Fin 3))) (f:=fun k => 2/3*r k-1/9)
    (g:=fun k => (r k)^2) (fun k _ => by nlinarith [sq_nonneg (r k-1/3)])
  rw [sum_sub_distrib, ← Finset.mul_sum,mass1,mass2] at s
  norm_num at s
  linarith

theorem anchor_criterion (hw : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (sym : ∀ i j, D j i = rev (D i j))
    (cyc : ∀ i j k, H i j k = H j k i) (flip : ∀ i j k, H i j k = H k j i)
    (free : Free H) (clean : ∀ i j k, D i j = out → D i k = out → H i j k = false)
    (hit : ∀ i, D i (a (f i)) = out) :
    tri w (fun x y z => ind (H x y z)) ≤
        5/9 + 2*(1/3 - avg w (q w D)) + 6*errorMass w D H f a := by
  linarith only [three_anchors w D H f a hw pos sym cyc flip free clean hit,cell_lower w f hw]

#print axioms localCount
#print axioms anchor_bound
#print axioms three_anchors
#print axioms cell_lower
#print axioms anchor_criterion
end
end Budget
