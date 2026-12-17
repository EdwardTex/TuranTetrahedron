import Bridge
namespace Bridge
open Finset
open scoped Classical
set_option maxHeartbeats 1300000
variable {V : Type}
/-- No independent set of size strictly greater than L within S. -/
def small (G : V → V → Prop) (S : Finset V) (L : ℕ) :=
  ∀ H : Finset V, H ⊆ S → (∀ a ∈ H, ∀ b ∈ H, a ≠ b → ¬ G a b) → H.card ≤ L
lemma restrictSmall {G : V → V → Prop} {S T : Finset V} {L : ℕ}
    (h : small G S L) (u : T ⊆ S) : small G T L :=
  fun H b => h H (Subset.trans b u)
lemma oneLess {G : V → V → Prop} {S T : Finset V} {L : ℕ} {v : V}
    (sym : ∀ i j, G i j → G j i)
    (h : small G S (L+1)) (u : T ⊆ S) (e : v ∈ S) (out : v ∉ T)
    (bad : ∀ i ∈ T, ¬G v i) : small G T L := by
  intro H sub ind
  have p : v ∉ H := fun a => out (sub a)
  have step : (insert v H).card ≤ L+1 := by
    apply h
    · exact insert_subset e (Subset.trans sub u)
    intro a ha b hb d
    rw [mem_insert] at ha hb
    rcases ha with rfl|i <;> rcases hb with rfl|j
    · exact (d rfl).elim
    · exact bad b (sub j)
    · exact fun k => bad a (sub i) (sym _ _ k)
    · exact ind a i b j d
  rw [card_insert_of_not_mem p] at step
  omega
/-- Two link graphs can each have missing edges. The intersection
    admits only small independent sets when both factors have bounded α. -/
theorem intersection (F G : V → V → Prop)
    (sf : ∀ i j, F i j → F j i) (sg : ∀ i j, G i j → G j i)
    (a b : ℕ) (S : Finset V) (f : small F S a) (g : small G S b)
    (ind : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F i j → G i j → False) :
    S.card < 2^(a+b) := by
  induction a generalizing b S with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨v,hv⟩ := h
      have p := f {v} (singleton_subset_iff.mpr hv) (by simp)
      simp at p
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
      positivity
  | succ a ia =>
    induction b generalizing S with
    | zero =>
      by_cases h : S.Nonempty
      · obtain ⟨v,hv⟩ := h
        have p := g {v} (singleton_subset_iff.mpr hv) (by simp)
        simp at p
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
        positivity
    | succ b ib =>
      by_cases h : S.Nonempty
      · obtain ⟨v,hv⟩ := h
        let D := S.erase v
        let P := D.filter fun i => ¬F v i
        let Q := D.filter fun i => F v i
        have up : P ⊆ S := Subset.trans (filter_subset _ _) (erase_subset _ _)
        have uq : Q ⊆ S := Subset.trans (filter_subset _ _) (erase_subset _ _)
        have pp : small F P a := oneLess sf f up hv
          (fun q => not_mem_erase v S (mem_filter.mp q).1) (fun i m => (mem_filter.mp m).2)
        have qq : small G Q b := by
          apply oneLess sg g uq hv (fun q => not_mem_erase v S (mem_filter.mp q).1)
          exact fun i m => ind v hv i (uq m) (Ne.symm (mem_erase.mp (mem_filter.mp m).1).1)
            (mem_filter.mp m).2
        have l := ia (b+1) P pp (restrictSmall g up) (fun i hi j hj => ind i (up hi) j (up hj))
        have r := ib Q (restrictSmall f uq) qq (fun i hi j hj => ind i (uq hi) j (uq hj))
        have both : Q.card + P.card = D.card := filter_card_add_filter_neg_card_eq_card (s:=D) (fun i => F v i)
        have er : D.card = S.card-1 := card_erase_of_mem hv
        rw [show a+1+(b+1)=a+(b+1)+1 by omega,pow_succ]
        rw [show a+1+b=a+(b+1) by omega] at r
        omega
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
        positivity
#print axioms intersection
theorem smallRemoval {x z N L dx dy P : ℝ} {a b c : Data}
    (hx : 0 < x) (hz : 0 < z) (hn : 0 < N)
    (h : Data.Ledger (x/z) a c) (i : Data.Ledger (x/z) b a) (j : Data.Ledger (x/z) c b)
    (count : 9*(P-5/9) = x*z^2*(Data.inc (x/z) a+Data.inc (x/z) b+Data.inc (x/z) c)
      -x^3*dx-z^3*dy)
    (ux : 0 ≤ dx) (uy : 0 ≤ dy)
    (ha : Data.gap (x/z) a - Data.penalty a c ≤ L/N)
    (hb : Data.gap (x/z) b - Data.penalty b a ≤ L/N)
    (hc : Data.gap (x/z) c - Data.penalty c b ≤ L/N) :
    P ≤ 5/9+x*z^2*L/(3*N) := by
  have t := Data.total (x/z) a b c hx hz rfl h i j count
  have e : x*z^2*L/(3*N) = x*z^2*(L/N)/3 := by field_simp; exact Or.inl (mul_comm _ _)
  rw [e]
  have m : 0 ≤ x*z^2 := by positivity
  linarith only [t,mul_le_mul_of_nonneg_left ha m,mul_le_mul_of_nonneg_left hb m,
    mul_le_mul_of_nonneg_left hc m,mul_nonneg (pow_nonneg hx.le 3) ux,
    mul_nonneg (pow_nonneg hz.le 3) uy]
#print axioms smallRemoval
