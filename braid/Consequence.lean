import Cone
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]
variable (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)

/-- Density in units of probability mass cubed. At total mass 1 this
is the probability of a face for three independent draws. -/
def faces (x : ℝ) (z : V → ℝ) :=
  5/9*x^3 + 3*x^2 * av z (fun i => (val (tag (u i)):ℝ)/9) +
  3*x * av z (fun i => av z fun j => (size (t i j):ℝ)/3) + triple z f
lemma av_total (z : V → ℝ) (c : ℝ) : av z (fun _ => c) = total z * c := by
  simp only [av,total,Finset.sum_mul]
lemma av_div (z : V → ℝ) (g : V → ℝ) (c : ℝ) :
    av z (fun i => g i/c) = av z g/c := by
  simp only [av,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
lemma identify (x : ℝ) (z : V → ℝ) :
    excess u t f x z = 9 * (faces u t f x z - 5/9*(x+total z)^3) := by
  unfold excess faces triple loss
  push_cast
  simp only [av_sub, av_total, av_div, av_mul]
  ring

theorem reduction (hf : permits u t f) (hc : ∀ i j k, f i j k = f j k i)
    (x : ℝ) (z : V → ℝ) (hz : 0 ≤ z) (hx : 11/9 * total z ≤ x) :
    ∃ y : V → ℝ, 0 ≤ y ∧ y ≤ z ∧
      faces u t f x z - 5/9*(x+total z)^3 +
        4/27*(x-11/9*total z)^2 * av z (fun i => (loss (u i) : ℝ)) ≤
      faces u t f (11/9*total y) y - 5/9*(20/9*total y)^3 := by
  obtain ⟨y,h0,h1,h⟩ := boundary u t f hf hc x z hz hx
  refine ⟨y,h0,h1,?_⟩
  rw [identify,identify] at h
  linarith only [h]

theorem bound (hf : permits u t f) (hc : ∀ i j k, f i j k = f j k i)
    (x : ℝ) (z : V → ℝ) (hz : 0 ≤ z)
    (hx : 11/20 ≤ x) (hM : x + total z = 1)
    (U : ℝ) (hu : 5/9 ≤ U)
    (hupp : ∀ y : V → ℝ, 0 ≤ y → y ≤ z →
      faces u t f (11/9*total y) y ≤ U*(20/9*total y)^3) :
    faces u t f x z + 4/27*(x-11/9*(1-x))^2 * av z (fun i => (loss (u i) : ℝ)) ≤
      5/9 + (U-5/9)*(20/9*(1-x))^3 := by
  obtain ⟨y,h0,h1,h⟩ := reduction u t f hf hc x z hz (by linarith)
  have ht : total y ≤ total z := Finset.sum_le_sum fun i _ => h1 i
  have hn : 0 ≤ total y := Finset.sum_nonneg fun i _ => h0 i
  have hp := pow_le_pow_left₀ (show 0 ≤ 20/9*total y by positivity)
    (show 20/9*total y ≤ 20/9*(1-x) by linarith) 3
  rw [hM,show total z = 1-x by linarith] at h
  linarith only [h,hupp y h0 h1,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu)]
#print axioms identify
#print axioms reduction
#print axioms bound
end Braid
