import Path
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]
variable (w : V → ℝ) (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)
def total (z : V → ℝ) := ∑ i, z i
/-- Nine times the unnormalised excess over 5/9. -/
def excess (x : ℝ) (z : V → ℝ) :=
  -3*x^2 * av z (fun i => (loss (u i) : ℝ)) +
   3*x * av z (fun i => av z fun j => 3*(size (t i j) : ℝ)-5) +
   triple z (fun i j k => 9*f i j k-5)
def adjusted (x y : ℝ) (z : V → ℝ) :=
  excess u t f x z + 4/3*(x-11/9*y)^2*av z (fun i => (loss (u i) : ℝ))
def sweep (M d : ℝ) := fun i => M*w i*(1-d*rate (u i))

lemma shift (M d : ℝ) (g : V → ℝ) :
    av (sweep w u M d) g = M * av w (fun i => (1-d*rate (u i))*g i) := by
  simp only [av,sweep,Finset.mul_sum,mul_assoc]
lemma splitAv (M d : ℝ) (g : V → V → ℝ) :
    av (sweep w u M d) (fun i => av (sweep w u M d) fun j => g i j) =
      M^2 * av w (fun i => av w fun j => (1-d*rate (u i))*(1-d*rate (u j))*g i j) := by
  simp only [av,sweep,Finset.mul_sum]
  simp only [pow_two,mul_assoc,mul_comm,mul_left_comm]
lemma splitTr (M d : ℝ) (g : V → V → V → ℝ) :
    triple (sweep w u M d) g = M^3 * triple w (fun i j k =>
      (1-d*rate (u i))*(1-d*rate (u j))*(1-d*rate (u k))*g i j k) := by
  simp only [triple,av,sweep,Finset.mul_sum]
  simp only [pow_succ,pow_zero,mul_one,mul_assoc,mul_comm,mul_left_comm]

lemma scaled (hw : ∑ i, w i = 1) (M d r : ℝ) :
    adjusted u t f (M*(r-d)) M (sweep w u M d) =
     M^3 * triple w (fun i j k => stepVal (u i) (u j) (u k) (t i j) (f i j k) r d) := by
  unfold adjusted excess
  rw [shift,splitAv,splitTr]
  unfold stepVal
  simp only [av_add, triple, av_const w hw]
  have pl (e : ℝ) (g : V → ℝ) :
      av w (fun i => e*(1-d*rate (u i))*g i) =
       e*av w (fun i => (1-d*rate (u i))*g i) := by
    simp only [mul_assoc,av_mul]
  have qa (e : ℝ) (g : V → V → ℝ) :
      av w (fun i => av w fun j => e*(1-d*rate (u i))*(1-d*rate (u j))*g i j) =
       e * av w (fun i => av w fun j => (1-d*rate (u i))*(1-d*rate (u j))*g i j) := by
    simp only [mul_assoc,av_mul]
  rw [pl,qa]
  ring

lemma expansion (hw : ∑ i, w i = 1) (M r : ℝ) :
    ∃ b c : ℝ, ∀ d : ℝ, adjusted u t f (M*(r-d)) M (sweep w u M d) =
     adjusted u t f (M*r) M (fun i => M*w i) +
      M^3*d*(velocity w u t f r + d*(b+d*c)) := by
  refine ⟨triple w (fun i j k => bend (u i) (u j) (u k) (t i j) (f i j k) r),
     triple w (fun i j k => cubic (u i) (u j) (u k) (t i j) (f i j k)), ?_⟩
  intro d
  have h := scaled w u t f hw M 0 r
  have hs : sweep w u M 0 = fun i => M*w i := by funext i; simp [sweep]
  rw [hs, sub_zero] at h
  rw [scaled w u t f hw, h]
  conv_lhs =>
    arg 2; arg 2; ext i j k; rw [cubicId]
  simp only [tr_add,tr_mul,velocity]
  ring
#print axioms expansion
end Braid
