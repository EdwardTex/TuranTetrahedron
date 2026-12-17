import Many
import Scalar
namespace Interlock
noncomputable section
set_option maxHeartbeats 1800000

-- Numerical input for one block, scaled by a common positive length.
structure Block where
  b : ℝ
  u : ℝ
  r : ℝ
  h : ℝ
  m : ℝ
  T : ℝ
  P : ℝ
  i : ℝ

def Good (l : ℝ) (B : Block) : Prop :=
  0 ≤ B.u ∧ B.u ≤ B.b ∧ 0 ≤ B.r ∧ 0 ≤ B.m ∧ B.m = B.u^2 - B.r^2 ∧
  B.h ≤ (B.b^3-B.u^3)/3 + B.u*B.r^2 - 2*B.r^3/3 ∧
  l-B.i ≤ B.b-B.u ∧ 0 ≤ B.T ∧ 0 ≤ B.P ∧ B.i*B.m ≤ B.T+B.u*B.P

def z (l : ℝ) (B : Block) := min B.u (1-l)
def net (B : Block) :=
  B.m+B.h-2*B.b^3/3-B.T-B.P+(B.b-B.u)^3/3
def pairFee (s : ℝ) : List Block → ℝ
  | [] => 0
  | B::xs => s^2*(B.u-5*s/12)+pairFee s xs
def total : List Block → ℝ
  | [] => 0
  | B::xs => net B - pairFee B.u xs + total xs

lemma block_net {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) {B : Block} (h : Good l B) :
    net B ≤ (1-l)*(z l B)^2-2*(z l B)^3/3 := by
  obtain ⟨hu,hb,hr,hm0,hm,hh,hj,ht,hp,hf⟩ := h
  exact (localFee hu hb hr hm0 hm hh hj ht hp hf).trans (cap (u:=B.u) hl hl')

lemma compare (xs : List Block) {l : ℝ} (hl' : l ≤ 1) {B : Block} (h : Good l B)
    (hb : ∀ C ∈ xs, B.u ≤ C.u) :
    z l B ^ 2 * fee (z l B) (xs.map (z l)) ≤ pairFee B.u xs := by
  induction xs with
  | nil => simp [fee,pairFee]
  | cons C xs ih =>
    have e := monotone (le_min h.1 (sub_nonneg.mpr hl')) (min_le_left B.u (1-l))
      (min_le_left C.u (1-l)) (hb C (by simp))
    rw [List.map_cons,fee,pairFee,mul_add]
    exact add_le_add e (ih (fun y hy => hb y (by simp [hy])))

theorem combine (xs : List Block) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (h : ∀ B ∈ xs, Good l B) (ho : xs.Pairwise (fun B C => B.u ≤ C.u)) :
    total xs ≤ (1-l)*squares (xs.map (z l)) - cost (xs.map (z l)) := by
  induction xs with
  | nil => simp [total,squares,cost]
  | cons B xs ih =>
    obtain ⟨hb,ht⟩ := List.pairwise_cons.mp ho
    have hh := h B (by simp)
    have hi := ih (fun y hy => h y (by simp [hy])) ht
    rw [List.map_cons,total,squares,cost]
    linarith only [hi,block_net hl hl' hh, compare xs hl' hh hb]

theorem allBlocks (xs : List Block) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (h : ∀ B ∈ xs, Good l B) (ho : xs.Pairwise (fun B C => B.u ≤ C.u)) :
    total xs + rest (xs.map (z l))/36 ≤ (1-l)^3/3 := by
  have he : ∀ w ∈ xs.map (z l), 0 ≤ w := by
    intro w hw
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hw
    exact le_min (h B hb).1 (sub_nonneg.mpr hl')
  have he' : (xs.map (z l)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact ho.imp (fun {a b} hab => min_le_min hab le_rfl)
  have hs : ∀ ys : List ℝ, 0 ≤ squares ys := by
    intro ys
    induction ys with
    | nil => simp [squares]
    | cons y ys ih => rw [squares]; positivity
  obtain ⟨r,hr,hr'⟩ := root (hs (xs.map (z l)))
  have hi := oneColor _ he he' hr hr' (1-l)
  linarith only [hi,combine xs hl hl' h ho,
    mul_nonneg (sq_nonneg (1-l-r)) (show 0 ≤ 1-l+2*r by linarith)]

theorem nonlinear {i v k : ℝ} (h : (i+v)*v^2-k ≤ v^3/3) :
    i*v^2+2*v^3/3 ≤ k := by linarith only [h]
end
end Interlock
#print axioms Interlock.allBlocks
#print axioms Interlock.nonlinear
