import Scale
noncomputable section
open Filter Topology
namespace Braid
variable {V : Type} [Fintype V]
variable (w : V → ℝ) (u : V → J) (t : V → V → M) (f : V → V → V → ℝ)

def value (x : ℝ) (z : V → ℝ) := adjusted u t f x (total z) z
lemma priceUnit (i : J) : 0 ≤ rate i ∧ rate i ≤ 1 := by
  have h := pricesOK i
  have h0 : (0:ℝ) ≤ price i := by exact_mod_cast h.1
  have h1 : (price i:ℝ) ≤ 650000000000 := by exact_mod_cast h.2.1
  unfold rate
  constructor <;> linarith

lemma formSweep (h0 : ∀ i, 0 ≤ w i) {x M d : ℝ} (hm : 0 < M)
    (hd : 0 < d) (hd1 : d < 1) (hx : 11/9*M ≤ x)
    (hs : total (fun i => M*w i) = M) :
    (∀ i, 0 ≤ sweep w u M d i) ∧ sweep w u M d ≤ (fun i => M*w i) ∧
    11/9 * total (sweep w u M d) ≤ x ∧
    adjusted u t f x M (sweep w u M d) ≤ value u t f x (sweep w u M d) := by
  have hL (i) : 0 ≤ sweep w u M d i := by
    apply mul_nonneg (mul_nonneg hm.le (h0 _))
    linarith only [hd1,mul_le_mul_of_nonneg_left (priceUnit (u i)).2 hd.le]
  have hU : sweep w u M d ≤ (fun i => M*w i) := by
    intro i
    apply mul_le_of_le_one_right (mul_nonneg hm.le (h0 _))
    exact sub_le_self _ (mul_nonneg hd.le (priceUnit (u i)).1)
  have ht : total (sweep w u M d) ≤ M :=
    (Finset.sum_le_sum fun i _ => hU i).trans hs.le
  refine ⟨hL,hU,by linarith,?_⟩
  have ht2 := pow_le_pow_left₀ (show 0 ≤ x-11/9*M by linarith)
    (show x-11/9*M ≤ x-11/9*total (sweep w u M d) by linarith) 2
  unfold value adjusted
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by norm_num))
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hL _) ?_
  change (0:ℝ) ≤ loss (u i)
  exact_mod_cast (pricesOK (u i)).2.2.2.2

lemma escape (hf : permits u t f) (hc : ∀ i j k, f i j k = f j k i)
    (h0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (M r ε : ℝ) (hm : 0 < M) (hr : 11/9 < r) (he : 0 < ε) :
    ∃ x : ℝ, ∃ z : V → ℝ, 11/9*total z ≤ x ∧ x ≤ M*r ∧
    (∀ i, 0 ≤ z i) ∧ z ≤ (fun i => M*w i) ∧
    value u t f (M*r) (fun i => M*w i) - ε*(M*r) < value u t f x z - ε*x := by
  obtain ⟨b,c,h⟩ := expansion w u t f hw M r
  let g := fun d : ℝ => M^3*(velocity w u t f r + d*(b+d*c)) + ε*M
  have hpos : 0 < g 0 := by
    have hv := advance w u t f h0 hf hc r hr.le
    simp only [g,zero_mul,add_zero]
    positivity
  have hct : Continuous g := by unfold g; fun_prop
  have hint : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < g d ∧ d < r-11/9 ∧ d < 1 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (hct.continuousAt.eventually (lt_mem_nhds hpos)).and
      ((gt_mem_nhds (sub_pos.mpr hr)).and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  obtain ⟨d,⟨hg,hd',hd1⟩,hd⟩ := (hint.and self_mem_nhdsWithin).exists
  have hd0 : 0 < d := hd
  have hM : total (fun i => M*w i) = M := by simp [total,← Finset.mul_sum,hw]
  have hx : 11/9*M ≤ M*(r-d) := by
    rw [mul_comm _ M]; exact mul_le_mul_of_nonneg_left (by linarith) hm.le
  obtain ⟨hz,hz',ha,hb⟩ := formSweep w u t f h0 hm hd0 hd1 hx hM
  refine ⟨M*(r-d),sweep w u M d,ha,
    mul_le_mul_of_nonneg_left (sub_le_self r hd0.le) hm.le,hz,hz',?_⟩
  have hg' := mul_pos hd0 hg
  unfold g at hg'
  have hV : value u t f (M*r) (fun i => M*w i) = adjusted u t f (M*r) M (fun i => M*w i) := by
    unfold value; rw [hM]
  rw [hV]
  linarith only [h d,hb,hg']
#print axioms escape
end Braid
