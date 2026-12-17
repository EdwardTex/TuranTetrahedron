import Transport
namespace Bridge
noncomputable section
open Cloth Shuttle
open scoped Classical
set_option maxHeartbeats 1200000
/-- w=x/z. k is the raw column width. l is its clipped value. -/
theorem localCost {w d m k l s g b hit f tax pay : ℝ}
    (hw : 0 < w) (hm : 0 < m) (hl : l = min k m)
    (scale : w*m = max (w*d) s)
    (col : k^2 ≤ g+b)
    (square : f^2 ≤ tax)
    (split : pay ≤ hit + (1-l/m)*f) :
    w*(2*k-d) + 2*pay ≤
      w/m*(g+b) + max 0 (s-w*d) + 2*hit + tax/(w*m) := by
  have a : w*(2*k-d)+w*m*(1-l/m)^2 = w*m-w*d+
      w/m*(k^2-(k-l)^2) - 2*w/m*(k-l)*(m-l) := by
    rw [hl]
    rcases le_total k m with h|h
    · rw [min_eq_left h]
      field_simp
      ring
    · rw [min_eq_right h]
      field_simp
      ring
  have y : 2*(1-l/m)*f ≤ w*m*(1-l/m)^2+tax/(w*m) := by
    rw [←sub_le_iff_le_add',le_div_iff₀ (mul_pos hw hm)]
    linarith only [square,sq_nonneg (w*m*(1-l/m)-f)]
  have e : w*m-w*d = max 0 (s-w*d) := by rw [scale]; rcases le_total (w*d) s with t|t <;> simp [max_eq_left, max_eq_right, t, sub_nonneg.mpr, sub_nonpos.mpr]
  have j : 0 ≤ 2*w/m*(k-l)*(m-l) := by
    rw [hl]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left _ _)))
      (sub_nonneg.mpr (min_le_right _ _))
  linarith only [a,e,j,y,split,mul_le_mul_of_nonneg_left col (div_pos hw hm).le,
    mul_nonneg (div_pos hw hm).le (sq_nonneg (k-l))]

lemma capped {m k d : ℝ} (hd : 0 < d) (hm : d ≤ m) (hu : m ≤ 1)
    (hk : 0 ≤ k) (hku : k < 1) (hkm : k ≤ m) :
    0 ≤ (1-k/m)/(1-k) ∧ (1-k/m)/(1-k) ≤ 1/d := by
  have p := hd.trans_le hm
  have z : k ≤ k/m := (le_div_iff₀ p).mpr (mul_le_of_le_one_right hk hu)
  exact ⟨div_nonneg (sub_nonneg.mpr ((div_le_one p).mpr hkm)) (by linarith),
    le_trans ((div_le_one (by linarith : 0 < 1-k)).mpr (by linarith))
      ((one_le_div hd).mpr (by linarith))⟩

variable {V Y : Type} [Fintype V] [Fintype Y] (μ : Mass V)
def density (M : V → ℝ) (m k : ℝ) (i : V) :=
  M i / m + (1-M i)*((1-k/m)/(1-k))
lemma densityFacts (M : V → ℝ) {d m k : ℝ} (h : ∀ i, 0 ≤ M i ∧ M i ≤ 1)
    (a : av μ M = k) (hd : 0 < d) (hm : d ≤ m) (hu : m ≤ 1)
    (hk : 0 ≤ k) (hku : k < 1) (hkm : k ≤ m) :
    av μ (density M m k) = 1 ∧ ∀ i, 0 ≤ density M m k i ∧ density M m k i ≤ 1/d := by
  constructor
  · unfold density
    simp only [div_eq_mul_inv,plus,right,minus,Shuttle.const,a]
    have e : 1-k ≠ 0 := by linarith
    field_simp
  intro i
  have e := capped hd hm hu hk hku hkm
  have j : 0 ≤ 1-M i := sub_nonneg.mpr (h i).2
  have b : 0 < m := hd.trans_le hm
  unfold density
  constructor
  · exact add_nonneg (div_nonneg (h i).1 b.le) (mul_nonneg j e.1)
  · have p := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd hm) (h i).1
    simp only [div_eq_mul_inv] at p e ⊢
    linarith only [p,mul_le_mul_of_nonneg_left e.2 j]

lemma averageBound (M A L : V → ℝ) {d : ℝ}
    (g : av μ M = 1) (h : ∀ i, 0 ≤ M i ∧ M i ≤ 1/d)
    (l : ∀ i, 0 ≤ L i) (hl : ∀ i, A i = 1-L i) :
    1-av μ L/d ≤ av μ (fun i => M i*A i) := by
  have e := mono μ (fun i => mul_le_mul_of_nonneg_right (h i).2 (l i))
  rw [left,one_div,inv_mul_eq_div] at e
  have k : av μ (fun i => M i*A i) =
      av μ M - av μ (fun i => M i*L i) := by
    rw [←minus]
    apply Shuttle.cong; intro i; rw [hl]; ring
  rw [k,g]
  linarith

lemma overlap {A H q t : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H) (hH : H ≤ 1) (hq : 0 ≤ q) (hqu : q < 1)
    (u : t ≤ 1-A) (v : t ≤ q*(1-H)) :
    t ≤ 1-A-H + A*H/(1-q) := by
  rcases le_total A (1-q) with h|h
  · have c : A*H ≤ A*H/(1-q) := by
      rw [le_div_iff₀ (by linarith : 0 < 1-q)]
      linarith only [mul_nonneg (mul_nonneg ha hh) hq]
    have e : q*(1-H) ≤ (1-A)*(1-H) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have c : H ≤ A*H/(1-q) := by
      rw [le_div_iff₀ (by linarith : 0 < 1-q)]
      linarith only [mul_le_mul_of_nonneg_right h hh]
    linarith
#print axioms localCost

lemma sqPay (R H : V → ℝ) (hr : ∀ i, 0 ≤ R i) (rt : av μ R = 1) :
    (av μ (fun i => R i*H i))^2 ≤ av μ (fun i => R i*(H i)^2) := by
  let a := av μ (fun i => R i*H i)
  have t := pos μ fun i => mul_nonneg (hr i) (sq_nonneg (H i-a))
  have c : av μ (fun i => R i*(H i-a)^2) =
      av μ (fun i => R i*(H i)^2)-2*a*a+a^2*av μ R := by
    change _ = _-2*a*av μ (fun i => R i*H i)+_
    rw [←left μ (2*a),←left μ (a^2),←minus,←plus]
    apply Shuttle.cong; intro i; ring
  rw [c,rt] at t
  change a^2 ≤ _
  linarith only [t]
variable (ν : Mass Y)
theorem shared (R : V → ℝ) (H : Y → V → ℝ) (tax bad : Y → Y → ℝ)
    (hr : ∀ i, 0 ≤ R i) (rt : av μ R = 1)
    (witness : ∀ b e, av μ (fun i => R i*(H b i*H e i)) ≤ bad b e+tax b e) :
    (av μ (fun i => R i*(av ν (fun b => H b i))))^2 ≤
      av ν (fun b => av ν (bad b)) + av ν (fun b => av ν (tax b)) := by
  apply le_trans (sqPay μ R _ hr rt)
  have t := mon2 ν ν witness
  simp only [plus] at t
  refine le_trans ?_ t
  have e : av ν (fun b => av ν (fun y => av μ (fun i => R i * (H b i * H y i)))) =
      av μ (fun i => R i*(av ν (fun b => H b i))^2) := by
    conv_rhs => arg 2; ext i; rw [pow_two,←Shuttle.prod]
    simp only [←left]
    rw [flip μ ν]
    apply Shuttle.cong; intro b; exact flip ν μ _
  exact le_of_eq e.symm
#print axioms shared
