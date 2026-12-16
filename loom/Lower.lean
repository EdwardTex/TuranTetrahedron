import Local
import Mathlib.Algebra.BigOperators.Fin
noncomputable section
namespace Loom.Ridge.Witness
abbrev W := Fin 4
def mode (b : Bool) : Dir := if b then 2 else 1
def c (b : Bool) : ℝ := if b then 1 else -2
def links (b : Bool) (i : W) : Mask :=
  let z : Array Mask := if b then #[635502,936882,1271181,1460124]
                        else #[936882,1271181,635502,1177102]
  z[i.val]!
def sets (b : Bool) (i j : W) : V :=
  let z : Array V := if b then #[17,29,51,46,29,9,51,35,51,51,18,19,46,35,19,3]
                       else #[9,51,29,57,51,18,51,19,29,51,17,49,57,19,49,17]
  z[4*i.val+j.val]!
def a (i : W) : Int := if i.val = 3 then 0 else 1
def f (i : W) : Int := if i.val = 3 then 3 else -1
def z (p : ℝ) (i : W) := ((a i:ℝ)+p*f i)/3
def obs (b : Bool) (d : Dir) (i j : W) := 3*score d (sets b i j)-60
def bil (b : Bool) (d : Dir) (A B : W → Int) := ∑ i, ∑ j, A i*B j*obs b d i j
theorem valid : ∀ b : Bool, (∀ i, legal (links b i).val = true) ∧
    (∀ i j, (links b i).val &&& (links b j).val &&& pairs (sets b i j) = 0 ∧
      sets b i j = sets b j i) ∧
    (∀ i, gap (links b i).val = 0 ∧
       diag (mode b) (links b i).val + mix (links b i).val = 10 ∧
       diag (mode b) (links b i).val + (if i.val = 3 then 1 else 0) = 5) := by native_decide
theorem stats : ∀ b : Bool,
    bil b 0 a a = 0 ∧ bil b 0 a f = 0 ∧ bil b 0 f a = 0 ∧ bil b 0 f f = -216 ∧
    bil b (mode b) a a = 0 ∧ bil b (mode b) a f = 18 ∧ bil b (mode b) f a = 18 ∧
    bil b (mode b) f f = if b then -198 else -252 := by native_decide
lemma norm (p : ℝ) : ∑ i, z p i = 1 := by
  simp [Fin.sum_univ_succ,z,a,f]
  ring
lemma nonneg (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (i : W) : 0 ≤ z p i := by
  unfold z a f
  split <;> push_cast <;> linarith
theorem counts (b : Bool) (p : ℝ) (d : Dir) :
    108*gain (z p) (sets b) d =
    (bil b d a a:ℝ)+p*bil b d a f+p*bil b d f a+p^2*bil b d f f := by
  have h : 108*gain (z p) (sets b) d = 9*av (z p) (fun i =>
      av (z p) (fun j => 3*(score d (sets b i j):ℝ)-60)) := by
    simp only [gain,sub,mul,const _ (norm p)]
    ring
  rw [h]
  unfold bil obs av z
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem ratio (b : Bool) (t p : ℝ) :
    Delta (z p) (links b) (mode b) t = t^2*p ∧
    G (z p) (sets b) (mode b) t = 2*t*p - (2-c b*t)*p^2 := by
  constructor
  · have row (i : W) : lossAt (mode b) t (links b i).val = if i.val = 3 then t^2 else 0 := by
      obtain ⟨h0,h1,h2⟩ := (valid b).2.2 i
      have e : (diag (mode b) (links b i).val:ℝ)+mix (links b i).val = 10 := by exact_mod_cast h1
      unfold lossAt
      rw [h0]
      split <;> rename_i he
      · rw [if_pos he] at h2
        have u : (diag (mode b) (links b i).val:ℝ)+1 = 5 := by exact_mod_cast h2
        push_cast
        linarith only [congrArg (fun x => t*(1-t)*x) e,congrArg (fun x => t^2*x) u]
      · rw [if_neg he] at h2
        have u : (diag (mode b) (links b i).val:ℝ)+0 = 5 := by exact_mod_cast h2
        push_cast
        linarith only [congrArg (fun x => t*(1-t)*x) e,congrArg (fun x => t^2*x) u]
    simp [Delta,av,row,Fin.sum_univ_succ,z,a,f]
    ring
  · obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8⟩ := stats b
    have h := counts b p 0
    have k := counts b p (mode b)
    rw [e1,e2,e3,e4] at h
    rw [e5,e6,e7,e8] at k
    unfold G c
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at k ⊢ <;>
      push_cast at k h <;>
      linarith only [h,congrArg (fun x => t*x) h,congrArg (fun x => t*x) k]
#print axioms valid
#print axioms ratio
#print axioms nonneg
theorem strict (b : Bool) (t K : ℝ) (ht : 0 < t) (hu : t ≤ 1) (hk : K*t < 2) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
       K*Delta (z p) (links b) (mode b) t < G (z p) (sets b) (mode b) t := by
  let p := min (1/2) ((2-K*t)*t/8)
  have h1 : 0 < (2-K*t)*t := mul_pos (by linarith) ht
  have hp : 0 < p := lt_min (by norm_num) (by linarith)
  have h2 : p ≤ 1/2 := min_le_left _ _
  have h3 : p ≤ (2-K*t)*t/8 := min_le_right _ _
  have e : 2-c b*t ≤ 4 := by unfold c; split <;> linarith
  refine ⟨p,hp,by linarith,?_⟩
  rw [(ratio b t p).1,(ratio b t p).2]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg p),
    mul_le_mul_of_nonneg_right h3 (le_of_lt hp),sq_pos_of_pos hp]
#print axioms strict
end Loom.Ridge.Witness
