
/- Base -/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
namespace Robust
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {A B : Type} [Fintype A] [Fintype B]

def short (d : ℝ) := max (1-d) 0
def I (w : A → ℝ) (f : A → ℝ) := ∑ x, w x * f x
lemma mono {w : A → ℝ} (hw : ∀ x, 0 ≤ w x) {f g : A → ℝ}
    (h : ∀ x, f x ≤ g x) : I w f ≤ I w g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
lemma pos {w : A → ℝ} (hw : ∀ x, 0 ≤ w x) {f : A → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ I w f :=
  sum_nonneg (fun i _ => mul_nonneg (hw i) (h i))
lemma addI (w : A → ℝ) (f g : A → ℝ) :
    I w (fun i => f i + g i) = I w f + I w g := by simp [I,mul_add,sum_add_distrib]
lemma subI (w : A → ℝ) (f g : A → ℝ) :
    I w (fun i => f i - g i) = I w f - I w g := by simp [I,mul_sub,sum_sub_distrib]
lemma mulI (w : A → ℝ) (f : A → ℝ) (c : ℝ) :
    I w (fun i => c * f i) = c * I w f := by
  unfold I
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring
def ramp (r d : ℝ) := min 1 (max ((1+r-d)/r) 0)
lemma ramp_01 (r d : ℝ) : 0 ≤ ramp r d ∧ ramp r d ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

lemma ramp_id {r : ℝ} (hr : 0 < r) (d : ℝ) :
    max (1+r-d) 0 ^ 2 = short d ^ 2 + 2*r*short d + r^2 * ramp r d ^ 2 ∧
    ramp r d * d = (1+r)*ramp r d - r*ramp r d ^ 2 - short d := by
  unfold ramp short
  by_cases k : d ≤ 1
  · have h : 1 ≤ (1+r-d)/r := (le_div_iff₀ hr).mpr (by linarith)
    rw [min_eq_left (le_trans h (le_max_left _ _)),max_eq_left (by linarith : 0 ≤ 1-d),
      max_eq_left (by linarith : 0 ≤ 1+r-d)]
    constructor <;> ring
  rw [max_eq_right (by linarith : 1-d ≤ 0)]
  by_cases j : d ≤ 1+r
  · have h : (1+r-d)/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    rw [max_eq_left (by linarith : 0 ≤ 1+r-d), max_eq_left
      (div_nonneg (by linarith : 0 ≤ 1+r-d) hr.le), min_eq_right h]
    have hy : r*((1+r-d)/r)=1+r-d := mul_div_cancel₀ _ hr.ne'
    constructor
    · linarith [congrArg (fun x : ℝ => x^2) hy]
    · linarith [congrArg (fun x : ℝ => x*((1+r-d)/r)) hy]
  · rw [max_eq_right (by linarith : 1+r-d ≤ 0),max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (by linarith : 1+r-d ≤ 0) hr.le), min_eq_right zero_le_one]
    simp


lemma missing {w t d u e m n : ℝ} (hw : 0 ≤ w) (hm : w ≤ m)
    (hd : m+d-u-t-e ≤ n) :
    w-(max (1+t-d) 0)^2/4 ≤ w*n+w*(u+e) := by
  have h : 1+w-max (1+t-d) 0 ≤ n+u+e := by linarith [le_max_left (1+t-d) 0]
  linarith [mul_le_mul_of_nonneg_left h hw, sq_nonneg (2*w-max (1+t-d) 0)]

lemma incoming {w t d : ℝ} (hw : w ≤ t) (ht : t ≤ 1) :
    w-(max (1+t-d) 0)^2/4 ≤ 1-short d := by
  unfold short
  rcases le_total d 1 with k|k
  · rw [max_eq_left (by linarith : 0 ≤ 1-d)]
    have h := le_max_left (1+t-d) (0:ℝ)
    linarith [sq_nonneg (2-max (1+t-d) 0)]
  · rw [max_eq_right (by linarith : 1-d ≤ 0)]
    linarith [sq_nonneg (max (1+t-d) 0)]

lemma pivot {t u e c i j b z db ka kb v : ℝ} (hd : t+u ≤ 1)
    (stat : short (t+u)^2 + 2*c + 2*(e+u+i) ≤ 2*(j+z))
    (count : t-v/4 ≤ b-j+c+db+ka+2*kb+e+t*u+(i-z)) :
    2+2*t^2 ≤ 4*(b+db+ka+2*kb)+v := by
  unfold short at stat
  rw [max_eq_left (by linarith : 0 ≤ 1-(t+u))] at stat
  linarith [sq_nonneg u]

lemma budget {ha hb va vb da db ka kb kx ε t : ℝ}
    (p : 0 ≤ ha) (pt : t ≤ 1) (v : 0 ≤ va) (w : 0 ≤ vb)
    (d : 0 ≤ da) (a : 0 ≤ ka) (_b : 0 ≤ kb) (x : 0 ≤ kx) (y : 0 ≤ ε)
    (st : 2*(ha+hb) = 3*(va+vb+2*(da+db)+2*(ka+kb+kx))-2*(ka+kb+kx)+ε)
    (lt : va+vb+2*(da+db)+2*(ka+kb+kx)+ε < 1/4) :
    4*(hb+db+ka+2*kb)+va+2*t*ha < 2-4*kx := by
  nlinarith [mul_nonneg (sub_nonneg.mpr pt) p]

theorem heavy (w d : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    {t b x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x)
    (piv : 2+2*t^2 ≤ b + I w (fun i => max (1+t-d i) 0 ^ 2))
    (bud : b + I w (fun i => short (d i)^2) +
      2*t*I w (fun i => short (d i)) < 2-4*x) :
    ∃ f : A → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ 2 < I w f ∧
      I w (fun i => f i*d i) ≤ 2*I w f-2-4*x := by
  have h : 0 < t := by
    rcases ht.eq_or_lt with e|e
    · subst t
      simp only [short,add_zero,mul_zero,zero_mul] at bud piv
      linarith
    · exact e
  let f := fun i => ramp t (d i)
  have eq : I w (fun i => max (1+t-d i) 0 ^ 2) =
      I w (fun i => short (d i)^2) + 2*t*I w (fun i => short (d i)) +
      t^2*I w (fun i => f i^2) := by
    rw [← mulI,← mulI,← addI,← addI]
    exact congrArg (I w) (funext (fun i => (ramp_id h (d i)).1))
  have eq' : I w (fun i => f i*d i) = (1+t)*I w f - t*I w (fun i => f i^2)
      - I w (fun i => short (d i)) := by
    rw [← mulI,← mulI,← subI,← subI]
    exact congrArg (I w) (funext (fun i => (ramp_id h (d i)).2))
  have c : 4*x < t^2*(I w (fun i => f i^2)-2) := by linarith
  have m : 2 < I w (fun i => f i^2) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (sub_nonpos.mpr hn)]
  have l : I w (fun i => f i^2) ≤ I w f := by
    apply mono hw
    intro i
    obtain ⟨p,q⟩ : 0 ≤ f i ∧ f i ≤ 1 := ramp_01 _ _
    nlinarith
  have n := lt_of_lt_of_le m l
  have low : 0 ≤ I w (fun i => short (d i)) := pos hw fun i => le_max_right _ _
  refine ⟨f,fun i => ramp_01 _ _,n,?_⟩
  have z : t^2 ≤ t := by nlinarith
  linarith [mul_le_mul_of_nonneg_right z (sub_nonneg.mpr m.le),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr n.le)]

lemma close {a b f g x : ℝ} (ha : 2 < a) (hb : 2 < b) (hx : 0 ≤ x)
    (hf : f ≤ 2*a-2-4*x) (hg : g ≤ 2*b-2-4*x) (h : a*b ≤ f+g+x) : False := by
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

theorem high {p f u d k l δ : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (window : δ ≤ 443/100000)
    (cert1 : l^2 ≤ 157/200*δ)
    (cert2 : f+177/1000*k ≤ 3/4*l^3)
    (bridge : l^3/4 ≤ u+2*d+l*k)
    (id : p-5/9 = f-3*u-6*d) : p ≤ 5/9 := by
  have ll : l ≤ 59/1000 := by nlinarith
  linarith [mul_nonneg hk (sub_nonneg.mpr ll)]
#print axioms missing
#print axioms incoming
#print axioms pivot
#print axioms budget
#print axioms heavy
#print axioms close
#print axioms high
end
end Robust
