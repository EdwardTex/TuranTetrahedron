import Joint
noncomputable section
namespace Loom.Ridge
variable {X : Type} [Fintype X]
def diag (d : Dir) (n : Nat) := if d = 1 then w1 n else w0 n
def lossAt (d : Dir) (t : ℝ) (n : Nat) :=
   t^2*(5-(diag d n:ℝ)) + t*(1-t)*(10-(diag d n:ℝ)-(mix n:ℝ)) +
    (1-t)^2*(gap n:ℝ)/4
lemma defect (x : Mask) (hx : legal x.val = true) (a : A) (ha : matchA a x) (d : Dir)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t^2*(irr a:ℝ)+(1-t)^2*(bad a:ℝ)/4 ≤ lossAt d t x.val := by
  cases a with
  | none =>
    have z0 : 1 ≤ gap x.val := by change 0 < gap x.val at ha; omega
    have z : (1:ℝ) ≤ (gap x.val:ℝ) := by exact_mod_cast z0
    have hd := (anyPack x).1 hx
    have h1 : diag d x.val ≤ 5 ∧ diag d x.val + mix x.val ≤ 10 := by
      unfold diag; split
      · exact ⟨hd.2.2.1,hd.2.2.2.2.1⟩
      · exact ⟨hd.2.1,hd.2.2.2.1⟩
    have h2 : (diag d x.val:ℝ) ≤ 5 := by exact_mod_cast h1.1
    have h3 : (diag d x.val:ℝ)+mix x.val ≤ 10 := by exact_mod_cast h1.2
    have h4 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
      (show 0 ≤ 10-(diag d x.val:ℝ)-mix x.val by linarith)
    simp only [lossAt,irr,bad,Int.cast_zero,Int.cast_one]
    linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (1-t)),h4,
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h2)]
  | some j =>
    change m j = x.val at ha
    rw [← ha]
    obtain ⟨hg,ha0,ha1,hb⟩ := rule j
    have hh : (diag d (m j):ℝ)+p j = 5 := by
      unfold diag
      split
      · exact_mod_cast ha1
      · exact_mod_cast ha0
    have he : (mix (m j):ℝ) = 5+p j := by exact_mod_cast hb
    simp only [lossAt,hg,irr,bad,Int.cast_zero,Nat.cast_zero,Int.cast_natCast]
    rw [he,show (diag d (m j):ℝ) = 5-p j by linarith only [hh]]
    apply le_of_eq
    ring

def Delta (w : X → ℝ) (x : X → Mask) (d : Dir) (t : ℝ) :=
  av w fun i => lossAt d t (x i).val
def G (w : X → ℝ) (s : X → X → V) (d : Dir) (t : ℝ) :=
  (1-6*t)*gain w s 0 + 6*t*gain w s d
theorem localBound (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (x : X → Mask) (hx : ∀ i, legal (x i).val = true)
    (s : X → X → V) (hs : ∀ i j, (x i).val &&& (x j).val &&& pairs (s i j) = 0)
    (d : Dir) (hd : d ≠ 0) (t : ℝ) (ht : 0 ≤ t) (hu : 6*t ≤ 1) :
    (16*t ≤ (1-t)^2 → t*G w s d t ≤ 2*Delta w x d t) ∧
    ∃ q : ℝ, 0 ≤ q ∧ (1-t)^2*q ≤ 4*Delta w x d t ∧
        16*(1-6*t)*(G w s d t-8*q)^3 ≤ 27*(Delta w x d t)^2 := by
  choose a ha using fun i => assign (x i) (hx i)
  have f := segment w hw hw' a s (fun i j =>
    turn _ _ _ _ _ (ha i) (ha j) (hs i j)) d hd t ht hu
  have h1 := mono w hw fun i => defect (x i) (hx i) (a i) (ha i) d t ht (by linarith)
  have h2 : t^2*P w a + (1-t)^2*Q w a/4 ≤ Delta w x d t := by
    unfold P Q Delta
    simp only [div_eq_mul_inv,add,mul,right] at h1
    simpa only [div_eq_mul_inv] using h1
  have hp : 0 ≤ P w a := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    change 0 ≤ (irr (a i) : ℝ)
    cases a i <;> simp [irr]
  have hq : 0 ≤ Q w a := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    change 0 ≤ (bad (a i) : ℝ)
    cases a i <;> simp [bad]
  change G w s d t ≤ _ at f
  have ht2 := mul_nonneg (sq_nonneg t) hp
  refine ⟨fun hl => ?_,Q w a,hq,by linarith only [ht2,h2],cubic _ _ _ _ _ hp hq ht hu f h2⟩
  linarith only [pole _ _ _ _ _ hp hq ht hu hl f h2,
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (P w a))]
#print axioms localBound
end Loom.Ridge
