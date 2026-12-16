import Local
import Mathlib.Algebra.BigOperators.Fin
noncomputable section
namespace Loom.Ridge.Family
abbrev W := Fin 6
def mode (b : Bool) : Dir := if b then 2 else 1
def c (b : Bool) : ℝ := if b then 0 else -1
def links (_b : Bool) (i : W) : Mask :=
  (#[635502,936882,1271181,840378,1177102,1460124] : Array Mask)[i.val]!
def sets (b : Bool) (i j : W) : V :=
  let z : Array V := if b then #[36,46,51,38,38,46,46,34,51,13,29,35,51,51,18,51,19,19,38,13,51,5,21,35,38,29,19,21,6,14,46,35,19,35,14,3]
                    else #[36,46,51,38,49,60,46,34,51,42,57,35,51,51,18,58,19,28,38,42,58,34,49,42,49,57,19,49,17,28,60,35,28,42,28,12]
  z[6*i.val+j.val]!
def a (i : W) : Int := if 3 ≤ i.val then 0 else 1
def f (i : W) : Int := if 3 ≤ i.val then 1 else -1
def z (p : ℝ) (i : W) := ((a i:ℝ)+p*f i)/3
def obs (b : Bool) (d : Dir) (i j : W) := 3*score d (sets b i j)-60
def bil (b : Bool) (d : Dir) (A B : W → Int) := ∑ i, ∑ j, A i*B j*obs b d i j
theorem valid : ∀ b : Bool, (∀ i, legal (links b i).val = true) ∧
    (∀ i j, (links b i).val &&& (links b j).val &&& pairs (sets b i j) = 0 ∧
      sets b i j = sets b j i) ∧
    (∀ i, gap (links b i).val = 0 ∧
       diag (mode b) (links b i).val + mix (links b i).val = 10 ∧
       diag (mode b) (links b i).val + (if 3 ≤ i.val then 1 else 0) = 5) := by native_decide
theorem stats : ∀ b : Bool,
    bil b 0 a a = 0 ∧ bil b 0 a f = 0 ∧ bil b 0 f a = 0 ∧ bil b 0 f f = -108 ∧
    bil b (mode b) a a = 0 ∧ bil b (mode b) a f = 18 ∧ bil b (mode b) f a = 18 ∧
    bil b (mode b) f f = if b then -108 else -126 := by native_decide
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
    G (z p) (sets b) (mode b) t = 2*t*p - (1-c b*t)*p^2 := by
  constructor
  · have row (i : W) : lossAt (mode b) t (links b i).val = if 3 ≤ i.val then t^2 else 0 := by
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
theorem scaled (b : Bool) (t : ℝ) :
    Delta (z (t/2)) (links b) (mode b) t = t^3/2 ∧
    G (z (t/2)) (sets b) (mode b) t = t^2*(3+c b*t)/4 := by
  rw [(ratio b t (t/2)).1,(ratio b t (t/2)).2]
  constructor <;> ring
#print axioms scaled
end Loom.Ridge.Family
