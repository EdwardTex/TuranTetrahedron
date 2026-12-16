import Bridge
noncomputable section
namespace Loom.Tie
abbrev W := Fin 6
def m (i : W) : Mask := (#[840378,936882,1271181,1273234,223666,823934] : Array Mask)[i.val]!
def s (i j : W) : V :=
 (#[5,13,51,58,58,38,13,9,29,50,50,46,51,29,12,13,51,62,
    58,50,13,9,50,62,58,50,51,50,50,62,38,46,62,62,62,36] : Array V)[6*i.val+j.val]!
def a (i : W) := (#[4,8,10,8,-6,6] : Array Int)[i.val]!
def b (i : W) := (#[-1,-2,0,-2,4,1] : Array Int)[i.val]!
def z (i : W) : ℝ := ((a i:ℝ)+r*b i)/30
def weight (i j : W) : Int := card (s i j)
def sum2 (p q : W → Int) : Int := ∑ i, ∑ j, p i * q j * weight i j
def sum1 (p : W → Int) : Int := ∑ i, p i * (gap (m i).val : Int)
theorem admissible : (∀ i, legal (m i).val = true) ∧
    (∀ i j, (m i).val &&& (m j).val &&& pairs (s i j) = 0 ∧ s i j = s j i) := by native_decide
theorem obs : (∑ i, a i) = 30 ∧ (∑ i, b i) = 0 ∧
    sum1 a = 0 ∧ sum1 b = 5 ∧ sum2 a a = 2940 ∧ sum2 a b = 90 ∧
    sum2 b a = 90 ∧ sum2 b b = -10 ∧
    ∀ i, 0 < a i + 2*b i ∧ 0 < a i + 3*b i := by native_decide
lemma bounds : 2 ≤ r ∧ r ≤ 3 := by constructor <;> nlinarith [rsq,rpos]
lemma valid : (∀ i, 0 < z i) ∧ (∑ i, z i) = 1 := by
  obtain ⟨h1,h2,_,_,_,_,_,_,h⟩ := obs
  constructor
  · intro i
    have h3 : (0:ℝ) < (a i:ℝ)+2*(b i:ℝ) := by exact_mod_cast (h i).1
    have h4 : (0:ℝ) < (a i:ℝ)+3*(b i:ℝ) := by exact_mod_cast (h i).2
    unfold z
    rcases le_total 0 (b i:ℝ) with k|k
    · linarith only [h3,mul_le_mul_of_nonneg_right bounds.1 k]
    · linarith only [h4,mul_le_mul_of_nonpos_right bounds.2 k]
  · have u : (∑ i, (a i:ℝ)) = 30 := by exact_mod_cast h1
    have v : (∑ i, (b i:ℝ)) = 0 := by exact_mod_cast h2
    unfold z
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,u,v]
    norm_num
def D := (∑ i, z i * (gap (m i).val:ℝ))/36
def G := (∑ i, z i * ∑ j, z j * (card (s i j):ℝ))/6 - 5/9
lemma defect : D = r/216 := by
  have t : 1080*D = (sum1 a:ℝ)+r*sum1 b := by
    unfold D sum1 z
    push_cast
    rw [show ∀ x : ℝ, 1080*(x/36)=30*x by intro x; ring,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [obs.2.2.1,obs.2.2.2.1] at t
  push_cast at t
  linarith only [t]
lemma excess : G = (3*r-2)/90 := by
  have t : 5400*(G+5/9) = (sum2 a a:ℝ)+r*sum2 a b+r*sum2 b a+6*sum2 b b := by
    unfold G sum2 z weight
    rw [sub_add_cancel]
    push_cast
    rw [show ∀ x : ℝ, 5400*(x/6)=900*x by intro x; ring]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linarith only [congrArg (fun x : ℝ => x*(b i:ℝ)*b j*card (s i j)) rsq]
  obtain ⟨_,_,_,_,aa,ab,ba,bb,_⟩ := obs
  rw [aa,ab,ba,bb] at t
  push_cast at t
  linarith only [t]
theorem sharp : 0 < D ∧ G = 2*C*D := by
  rw [excess,defect]
  unfold C
  constructor
  · linarith [bounds.1]
  · linarith only [rsq]
#print axioms admissible
#print axioms valid
#print axioms sharp
end Loom.Tie
