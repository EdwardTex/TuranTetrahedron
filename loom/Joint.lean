import Ridge
noncomputable section
namespace Loom.Ridge
variable {X : Type} [Fintype X]
def av (w : X → ℝ) (a : X → ℝ) := ∑ i, w i*a i
lemma add (w : X → ℝ) (a b : X → ℝ) :
    av w (fun i => a i + b i) = av w a + av w b := by simp [av,mul_add,Finset.sum_add_distrib]
lemma sub (w : X → ℝ) (a b : X → ℝ) :
    av w (fun i => a i - b i) = av w a - av w b := by simp [av,mul_sub,Finset.sum_sub_distrib]
lemma mul (w : X → ℝ) (c : ℝ) (a : X → ℝ) :
    av w (fun i => c * a i) = c * av w a := by simp [av,Finset.mul_sum,mul_left_comm]
lemma right (w : X → ℝ) (c : ℝ) (a : X → ℝ) :
    av w (fun i => a i * c) = av w a * c := by simp [av,Finset.sum_mul,mul_assoc]
lemma const (w : X → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) :
    av w (fun _ => c) = c := by simp [av,← Finset.sum_mul,hw]
lemma mono (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) {a b : X → ℝ} (h : ∀ i, a i ≤ b i) :
    av w a ≤ av w b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
def P (w : X → ℝ) (a : X → A) := av w fun i => (irr (a i):ℝ)
def Q (w : X → ℝ) (a : X → A) := av w fun i => (bad (a i):ℝ)
def gain (w : X → ℝ) (s : X → X → V) (d : Dir) :=
    (av w fun i => av w fun j => (score d (s i j):ℝ))/4 - 5
lemma psd (w : X → ℝ) (a : X → A) (d : Dir) :
    0 ≤ av w fun i => av w fun j =>
      ∑ k, (u d k:ℝ)*(vec d k (a i):ℝ)*(vec d k (a j):ℝ) := by
  let x (k : T) (i : X) := (vec d k (a i):ℝ)
  calc
    (0:ℝ) ≤ ∑ k, (u d k:ℝ) * (av w (x k))^2 := by
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (by exact_mod_cast (coeff d).2 k) (sq_nonneg _)
    _ = _ := by
      unfold av x
      simp only [sq,Finset.mul_sum,Finset.sum_mul]
      conv_rhs =>
        arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem endpoint (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (a : X → A) (s : X → X → V) (hs : ∀ i j, permit (a i) (a j) (s i j) = true) (d : Dir) :
    gain w s d ≤ (if d = 0 then -(P w a)^2 else P w a / 3) + 8*Q w a := by
  have hh := (psd w a d).trans (mono w hw fun i => mono w hw fun j =>
    upper d (a i) (a j) (s i j) (hs i j))
  have he : 0 < (e d:ℝ) := by exact_mod_cast (coeff d).1
  unfold gain P Q
  by_cases h : d = 0
  · simp only [if_pos h,add,sub,const w hw',mul,right,mul_assoc] at hh
    rw [if_pos h]
    have r := nonneg_of_mul_nonneg_right hh he
    linarith only [r]
  · simp only [if_neg h,add,sub,const w hw',mul] at hh
    rw [if_neg h]
    have r := nonneg_of_mul_nonneg_right hh he
    linarith only [r]

theorem segment (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (a : X → A) (s : X → X → V) (hs : ∀ i j, permit (a i) (a j) (s i j) = true)
    (d : Dir) (hd : d ≠ 0) (t : ℝ) (ht : 0 ≤ t) (hu : 6*t ≤ 1) :
    (1-6*t)*gain w s 0 + 6*t*gain w s d ≤
      2*t*P w a-(1-6*t)*(P w a)^2+8*Q w a := by
  have h0 := endpoint w hw hw' a s hs 0
  have h1 := endpoint w hw hw' a s hs d
  rw [if_pos rfl] at h0
  rw [if_neg hd] at h1
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h1 ht]
#print axioms endpoint
#print axioms segment
end Loom.Ridge
