import Rank
namespace Rank
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
def hit (u x : ℝ) : ℝ := if u ≤ x then 1 else 0
lemma nested (u x y : ℝ) : hit u (min x y) = hit u x * hit u y := by
  unfold hit
  by_cases h : u ≤ x <;> simp [le_min_iff,h]

def Resolves (S : Finset ℝ) (c : ℝ → ℝ) :=
  ∀ x ∈ S, (∑ u ∈ S, c u * hit u x) = x

lemma resolution (S : Finset ℝ) (hn : ∀ x ∈ S, 0 ≤ x) :
    ∃ c : ℝ → ℝ, (∀ x ∈ S, 0 ≤ c x) ∧ Resolves S c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · exact ⟨fun _ => 0, by simp, by simp [Resolves]⟩
    let a := S.max' h
    have ha : a ∈ S := max'_mem S h
    let T := S.erase a
    have top : ∀ x ∈ T, x < a := by
      intro x hx
      exact lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hx)) (mem_erase.mp hx).1
    obtain ⟨c,hc,hr⟩ := ih T (erase_ssubset ha) (fun x hx => hn x (mem_of_mem_erase hx))
    have cap : (∑ u ∈ T, c u) ≤ a := by
      rcases T.eq_empty_or_nonempty with ht|ht
      · rw [ht,sum_empty];exact hn a ha
      have r := hr _ (max'_mem T ht)
      have t := top _ (max'_mem T ht)
      apply le_trans _ t.le
      rw [←r] -- replace only the target height
      exact le_of_eq (sum_congr rfl fun x hx => by simp [hit,le_max' T x hx])
    let d := fun x => if x = a then a - (∑ u ∈ T,c u) else c x
    refine ⟨d,?_,?_⟩
    · intro x hx
      by_cases he : x = a
      · simp [d,he,cap]
      · simpa [d,he] using hc x (mem_erase.mpr ⟨he,hx⟩)
    intro x hx
    have eq : (∑ u ∈ S,d u*hit u x) =
        (∑ u ∈ T,c u*hit u x)+(a-(∑ u ∈ T,c u))*hit a x := by
      rw [←sum_erase_add _ _ ha]
      congr 1
      · exact sum_congr rfl fun u hu => by simp [d,(mem_erase.mp hu).1]
      · simp [d]
    rw [eq]
    by_cases e : x = a
    · subst x
      have l : (∑ u ∈ T,c u*hit u a) = ∑ u ∈ T,c u :=
        sum_congr rfl fun u hu => by simp [hit,(top u hu).le]
      rw [l];simp [hit]
    have tx : x ∈ T := mem_erase.mpr ⟨e,hx⟩
    rw [hr x tx];simp [hit,not_le.mpr (top _ tx)]

lemma kernel {S : Finset ℝ} {c : ℝ → ℝ} (hc : Resolves S c)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    min x y = ∑ u ∈ S,c u*(hit u x*hit u y) := by
  have h : min x y ∈ S := by
    rcases le_total x y with l|l
    · rwa [min_eq_left l]
    · rwa [min_eq_right l]
  simpa only [nested] using (hc _ h).symm

variable {E J : Type}
def bil (A : Finset E) (B : Finset J) (f a : E → ℝ) (g b : J → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ B, f i*g j*min (a i) (b j)
def curve (A : Finset E) (f a : E → ℝ) (u : ℝ) := ∑ i ∈ A,f i*hit u (a i)

lemma bil_repr (A : Finset E) (B : Finset J) (f a : E → ℝ) (g b : J → ℝ)
    {S : Finset ℝ} {c : ℝ → ℝ} (hc : Resolves S c)
    (ha : ∀ i ∈ A,a i ∈ S) (hb : ∀ j ∈ B,b j ∈ S) :
    bil A B f a g b = ∑ u ∈ S,c u * (curve A f a u * curve B g b u) := by
  unfold bil curve
  simp only [sum_mul,mul_sum]
  conv_rhs => arg 2; ext; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [kernel hc (ha i hi) (hb j hj),mul_sum]
  apply sum_congr rfl
  intros
  ring

lemma young (A : Finset E) (B : Finset J) (f a : E → ℝ) (g b : J → ℝ)
    (ha : ∀ i ∈ A,0 ≤ a i) (hb : ∀ j ∈ B,0 ≤ b j) :
    bil A B f a g b ≤ bil A A f a f a + bil B B g b g b /4 := by
  let S := A.image a ∪ B.image b
  obtain ⟨c,hc,hr⟩ := resolution S (by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact ha i hi
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact hb j hj)
  have a1 : ∀ i ∈ A, a i ∈ S := fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have b1 : ∀ j ∈ B, b j ∈ S := fun j hj => mem_union_right _ (mem_image_of_mem _ hj)
  rw [bil_repr _ _ _ _ _ _ hr a1 b1,bil_repr _ _ _ _ _ _ hr a1 a1,
      bil_repr _ _ _ _ _ _ hr b1 b1,div_eq_mul_inv,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro u hu
  linarith [mul_nonneg (hc u hu) (sq_nonneg (curve A f a u - curve B g b u/2))]

variable {V : Type} [Fintype V] [DecidableEq V]
namespace Board
variable (G : Board V)
def top (v : V → ℝ) (u : ℝ) := univ.filter fun i => u ≤ v i
def area (v : V → ℝ) (u : ℝ) := mass G.w (top v u)
def heights (z : V × V) := max (G.t z.1) (G.t z.2)
def prices (z : V × V) := G.q z.1 z.2
def energy := bil univ univ G.prices G.heights G.prices G.heights

lemma rect_exp (v : V → ℝ) (u : ℝ) :
    rect G.p (top v u) (top v u) =
    ∑ i, ∑ j, G.p i j * (hit u (v i)*hit u (v j)) := by
  simp only [rect,top,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : u ≤ v i
  · simp [h,hit]
  · simp [h,hit]

lemma mins (v : V → ℝ) (u t : ℝ) :
    min (G.area v u) (G.area v t) = ∑ i, G.w i*(hit u (v i)*hit t (v i)) := by
  have dec {a b : ℝ} (h : a ≤ b) : G.area v b ≤ G.area v a :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hi).2⟩)
      (fun i _ _ => G.wn i)
  have eq (s) : G.area v s = ∑ i, G.w i*hit s (v i) := by
    simp [area,mass,top,sum_filter,hit]
  rcases le_total u t with h|h
  · rw [min_eq_right (dec h),eq]
    exact sum_congr rfl fun i _ => by
      by_cases m : t ≤ v i
      · simp [hit,m,h.trans m]
      · simp [hit,m]
  · rw [min_eq_left (dec h),eq]
    exact sum_congr rfl fun i _ => by
      by_cases m : u ≤ v i
      · simp [hit,m,h.trans m]
      · simp [hit,m]

lemma areaNorm {S : Finset ℝ} {c : ℝ → ℝ} (v : V → ℝ) (hr : Resolves S c)
    (hv : ∀ i, v i ∈ S) :
    bil S S c (G.area v) c (G.area v) = ∑ i, G.w i*(v i)^2 := by
  unfold bil
  simp_rw [G.mins v,mul_sum]
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [←hr (v i) (hv i),sq,sum_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem charge (v : V → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, ∑ j, G.p i j*min (v i) (v j)) ≤
    (∑ i, G.w i*(v i)^2) + G.energy/4 := by
  let S := univ.image v
  obtain ⟨c,hc,hr⟩ := resolution S (by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact hv i)
  have hi (i) : v i ∈ S := mem_image_of_mem _ (mem_univ _)
  have repr : (∑ i, ∑ j, G.p i j * min (v i) (v j)) =
      ∑ u ∈ S,c u * rect G.p (top v u) (top v u) := by
    simp_rw [G.rect_exp v,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [kernel hr (hi i) (hi j),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [repr,← G.areaNorm v hr hi]
  have yp := young S univ c (G.area v) G.prices G.heights (fun u _ => G.mn _)
    (fun e _ => (G.tn e.1).trans (le_max_left _ _))
  apply le_trans _ yp
  apply sum_le_sum
  intro u hu
  rw [Fintype.sum_prod_type]
  have r := mul_le_mul_of_nonneg_left (G.threshold (top v u)) (hc u hu)
  apply le_trans r
  unfold rect F
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum fun j _ => by simp [area,prices,heights,mul_assoc,min_comm]

#print axioms charge
end Board
end
end Rank
