import Escape
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Braid
variable {V : Type} [Fintype V]
variable (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)

def box (x : ℝ) (z : V → ℝ) :=
  (Set.Icc (0:ℝ) x ×ˢ Set.Icc (0:V → ℝ) z) ∩
    {q : ℝ × (V → ℝ) | 11/9 * total q.2 ≤ q.1}

lemma compactBox (x : ℝ) (z : V → ℝ) : IsCompact (box x z) := by
  refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
  apply isClosed_le _ continuous_fst
  unfold total
  fun_prop

lemma valContinuous : Continuous fun q : ℝ × (V → ℝ) => value u t f q.1 q.2 := by
  unfold value adjusted excess av triple total
  unfold av
  fun_prop

lemma preBoundary
    (hf : permits u t f) (hc : ∀ i j k, f i j k = f j k i)
    (x : ℝ) (z : V → ℝ) (hz : 0 ≤ z) (hx : 11/9 * total z ≤ x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ y : V → ℝ, 0 ≤ y ∧ y ≤ z ∧
      value u t f x z - ε*x ≤ excess u t f (11/9*total y) y := by
  have hz0 : 0 ≤ total z := Finset.sum_nonneg fun i _ => hz i
  have hx0 : 0 ≤ x := by linarith
  have hin : (x,z) ∈ box x z := ⟨⟨⟨hx0,le_rfl⟩,⟨hz,le_rfl⟩⟩,hx⟩
  let G := fun q : ℝ × (V → ℝ) => value u t f q.1 q.2 - ε*q.1
  have hg : Continuous G := (valContinuous u t f).sub (continuous_const.mul continuous_fst)
  obtain ⟨⟨r,y⟩,⟨⟨⟨hr0,hr1⟩,⟨hy0,hy1⟩⟩,hr⟩,hmax⟩ :=
    (compactBox x z).exists_isMaxOn ⟨(x,z),hin⟩ hg.continuousOn
  change 0 ≤ r at hr0
  change r ≤ x at hr1
  change 0 ≤ y at hy0
  change y ≤ z at hy1
  change 11/9*total y ≤ r at hr
  have hh : value u t f x z - ε*x ≤ value u t f r y - ε*r := hmax hin
  refine ⟨y,hy0,hy1,?_⟩
  have hm : 0 ≤ total y := Finset.sum_nonneg fun i _ => hy0 i
  rcases hm.eq_or_lt with h0|h0
  · have t0 : y = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy0 j)).mp h0.symm i (Finset.mem_univ i)
    subst y
    simp [value,adjusted,excess,triple,av,total] at hh ⊢
    linarith only [hh,mul_nonneg he.le hr0]
  rcases hr.eq_or_lt with heq|hlt
  · unfold value adjusted at hh
    rw [← heq] at hh
    norm_num at hh
    have e0 : 0 ≤ ε*(11/9*total y) := mul_nonneg he.le (by positivity)
    unfold value adjusted
    linarith only [hh,e0]
  let w := fun i => y i / total y
  have h0w : ∀ i, 0 ≤ w i := fun i => div_nonneg (hy0 i) h0.le
  have hw : ∑ i, w i = 1 := by
    unfold w
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ h0.ne'
  have hwy : (fun i => total y*w i) = y := by
    funext i; unfold w; exact mul_div_cancel₀ _ h0.ne'
  obtain ⟨p,q,hp,hp',hq,hq',hplus⟩ := escape w u t f hf hc h0w hw (total y)
    (r/total y) ε h0 ((lt_div_iff₀ h0).mpr hlt) he
  rw [mul_div_cancel₀ _ h0.ne'] at hp' hplus
  rw [hwy] at hq' hplus
  have hp0 : 0 ≤ p := by
    have hq0 : 0 ≤ total q := Finset.sum_nonneg fun i _ => hq i
    linarith only [hp,hq0]
  have hin' : (p,q) ∈ box x z :=
    ⟨⟨⟨hp0,hp'.trans hr1⟩,⟨hq,hq'.trans hy1⟩⟩,hp⟩
  exact False.elim (not_lt.mpr (hmax hin') hplus)

theorem boundary (hf : permits u t f) (hc : ∀ i j k, f i j k = f j k i)
    (x : ℝ) (z : V → ℝ) (hz : 0 ≤ z) (hx : 11/9 * total z ≤ x) :
    ∃ y : V → ℝ, 0 ≤ y ∧ y ≤ z ∧
      excess u t f x z + 4/3*(x-11/9*total z)^2 * av z (fun i => (loss (u i) : ℝ)) ≤
        excess u t f (11/9*total y) y := by
  let B := fun q : V → ℝ => excess u t f (11/9*total q) q
  have cont : Continuous B := by unfold B excess total triple av; fun_prop
  obtain ⟨y,⟨hy0,hy1⟩,hy⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hz) cont.continuousOn
  refine ⟨y,hy0,hy1,?_⟩
  change value u t f x z ≤ B y
  by_contra! hn
  have hz0 : 0 ≤ total z := Finset.sum_nonneg fun i _ => hz i
  have hx0 : 0 ≤ x := by linarith
  let ε := (value u t f x z - B y)/(x+1)
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨q,hq0,hq1,hq⟩ := preBoundary u t f hf hc x z hz hx ε he
  have lim : value u t f x z - ε*x ≤ B y := hq.trans (hy (show q ∈ Set.Icc 0 z from ⟨hq0,hq1⟩))
  have eq : ε*(x+1) = value u t f x z - B y :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [he,eq,lim]
#print axioms boundary
end Braid
