import GeneralizedFDF.Model

open Pivot Finset
namespace GeneralizedFDF.Model
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V] (G : Model V)

/-- The missing-pair relation is transitive. Reflexivity and symmetry
already follow from the orientation axioms. -/
def Multipartite : Prop :=
  ∀ x y z, G.M x y = 1 → G.M y z = 1 → G.M x z = 1

namespace Parts

abbrev Part (x : V) := {i : V // G.M x i = 1}
def wt (x : V) : Part G x → ℝ := fun i => G.w i
lemma wt_nn (x : V) (i : Part G x) : 0 ≤ wt G x i := G.hw i

lemma dich (x y : V) : G.M x y = 0 ∨ G.M x y = 1 := by
  unfold M
  rcases G.trich x y with h|h|h <;> simp [h.1,h.2]

lemma subI_eq (x : V) (f : V → ℝ) :
    I (wt G x) (fun i => f i) = I G.w (fun i => G.M x i * f i) := by
  let s := univ.filter (fun i => G.M x i = 1)
  have hs (i : V) : i ∈ s ↔ G.M x i = 1 := by simp [s]
  change (∑ i : Part G x, G.w i * f i) = _
  rw [← sum_subtype s hs (fun i => G.w i * f i)]
  unfold s I
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases dich G x i with h|h <;> simp [h]

lemma mass_eq (x : V) : Board.mass (wt G x) = G.b x := by
  simpa [I, Board.mass, b] using subI_eq G x (fun _ => 1)

lemma subI_le (x : V) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    I (wt G x) (fun i => f i) ≤ I G.w f := by
  rw [subI_eq]
  exact mono G.hw (fun i => mul_le_of_le_one_left (hf i) (G.M_le_one x i))

lemma sym {x y : V} (h : G.M x y = 1) : G.M y x = 1 := by
  rwa [G.M_symm]

variable (ht : G.Multipartite)

include ht in
lemma same {x y : V} (h : G.M x y = 1) : G.b y = G.b x := by
  have he : G.M y = G.M x := by
    funext z
    rcases dich G x z with j|j
    · rcases dich G y z with k|k
      · exact k.trans j.symm
      · exact (zero_ne_one (j.symm.trans (ht x y z h k))).elim
    · exact (ht y x z (sym G h) j).trans j.symm
  rw [b, b, he]

include ht in
lemma sep {x y : V} (h : G.M x y = 0) (z : V) :
    G.M x z + G.M y z ≤ 1 := by
  rcases dich G x z with a|a
  · linarith [G.M_le_one y z]
  rcases dich G y z with b|b
  · linarith
  linarith [ht x z y a (sym G b)]

include ht in
lemma subI_two {x y : V} (h : G.M x y = 0) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    I (wt G x) (fun i => f i) + I (wt G y) (fun i => f i) ≤ I G.w f := by
  rw [subI_eq,subI_eq,← addI]
  apply mono G.hw
  intro i
  rw [← add_mul]
  exact mul_le_of_le_one_left (hf i) (sep G ht h i)

include ht in
lemma pair {x y : V} (h : G.M x y = 0) : G.b x + G.b y ≤ 1 := by
  unfold b
  rw [← addI, ← G.I_const 1]
  exact mono G.hw (sep G ht h)

include ht in
lemma triple {x y z : V} (h : G.M x y = 0) (k : G.M x z = 0)
    (l : G.M y z = 0) : G.b x + G.b y + G.b z ≤ 1 := by
  unfold b
  rw [← addI, ← addI, ← G.I_const 1]
  apply mono G.hw
  intro i
  rcases dich G z i with a|a <;> linarith [sep G ht h i,sep G ht k i,sep G ht l i]

include ht in
lemma across {x y : V} (h : G.M x y = 0) (i : Part G x) (j : Part G y) :
    (G.arc i j = 1 ∧ G.arc j i = 0) ∨ (G.arc i j = 0 ∧ G.arc j i = 1) := by
  rcases G.trich i j with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  have q : G.M i j = 1 := by simp [M, a.1, a.2]
  have r := ht x j y (ht x i j i.property q) (sym G j.property)
  linarith

lemma cut_hi (i j k : V) : G.cut i j k ≤ G.arc i j * G.arc j k := by
  unfold cut
  rw [mul_assoc (G.M i k)]
  exact le_trans (mul_le_of_le_one_right
    (mul_nonneg (G.M_nonneg _ _) (mul_nonneg (G.arc_nonneg _ _) (G.arc_nonneg _ _)))
    (sub_le_self _ (G.bounds _ _ _).1))
    (mul_le_of_le_one_left (mul_nonneg (G.arc_nonneg _ _) (G.arc_nonneg _ _))
      (G.M_le_one _ _))

include ht in
lemma square {x y : V} (h : G.M x y = 0) (i : Part G x) (j : Part G y)
    (k : Part G x) (m : Part G y) :
    G.arc i j * G.arc j k * (G.arc k m * G.arc m i) ≤
      G.cut i j k + G.cut j k m + G.cut k m i + G.cut m i j := by
  have a : G.M i k = 1 := ht i x k (sym G i.property) k.property
  have b : G.M j m = 1 := ht j y m (sym G j.property) m.property
  have nn := add_nonneg (add_nonneg (add_nonneg (G.cut_nonneg i j k)
    (G.cut_nonneg j k m)) (G.cut_nonneg k m i)) (G.cut_nonneg m i j)
  rcases across G ht h i j with e|e
  · rcases across G ht h k j with f|f
    · simpa only [f.2, mul_zero, zero_mul] using nn
    rcases across G ht h k m with g|g
    · rcases across G ht h i m with r|r
      · simpa only [r.2, mul_zero, zero_mul] using nn
      unfold cut
      rw [e.1,f.2,g.1,r.2,a,b,sym G a,sym G b]
      linarith [G.free i j k m]
    · rw [g.1,zero_mul,mul_zero]
      exact nn
  · rw [e.1,zero_mul,zero_mul]
    exact nn

def board {x y : V} (t : G.Multipartite) (h : G.M x y = 0) :
    Board (Part G x) (Part G y) where
  p i j := G.arc i j
  q j i := G.arc j i
  l i j k := G.cut i j k
  r j i m := G.cut j i m
  bin := across G t h
  ls _ _ _ := ⟨G.cut_nonneg _ _ _, cut_hi G _ _ _⟩
  rs _ _ _ := ⟨G.cut_nonneg _ _ _, cut_hi G _ _ _⟩
  hit := square G t h


include ht in
lemma degree {x y : V} (h : G.M x y = 0) (i : Part G x) :
    G.o i + G.b x + G.b y ≤ I (wt G y) (fun j => G.arc i j) + 1 := by
  unfold b o
  rw [subI_eq G y (G.arc i)]
  conv_rhs => rhs; rw [← G.I_const 1]
  rw [← addI, ← addI, ← addI]
  apply mono G.hw
  intro j
  rcases dich G x j with a|a
  · rcases dich G y j with k|k
    · simp only [a,k,zero_mul]
      linarith [G.arc_le_one i j]
    · simp only [a,k,one_mul,add_zero,le_refl]
  · have e := ht i x j (sym G i.property) a
    have k : G.M y j = 0 := by linarith [sep G ht h j, G.M_nonneg y j]
    rw [a,k,zero_mul]
    unfold M at e
    linarith [G.arc_nonneg j i]

include ht in
lemma loss {x y : V} (h : G.M x y = 0) {L : ℝ} (hl : L = G.b x + G.b y - 2/3) :
    (board G ht h).loss (wt G x) (wt G y) L ≤
    I (wt G x) (fun i => (G.o i - 1/3)^2) := by
  apply mono (wt_nn G x)
  intro i
  let u := I (wt G y) (fun j => G.arc i j)
  change (max (L-u) 0)^2 ≤ (G.o i - 1/3)^2
  rcases le_total 0 (L-u) with r|r
  · rw [max_eq_left r]
    have k : L-u ≤ 1/3-G.o i := by
      dsimp [u]
      linarith [degree G ht h i]
    nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 1/3-G.o i+(L-u) by linarith)]
  · rw [max_eq_right r]
    simpa using sq_nonneg (G.o i - 1/3)

include ht in
lemma loss_total {x y : V} (h : G.M x y = 0) {L : ℝ}
    (hl : L = G.b x + G.b y - 2/3) :
    (board G ht h).loss (wt G x) (wt G y) L +
      (board G ht h).flip.loss (wt G y) (wt G x) L ≤
        I G.w (fun i => (G.o i - 1/3)^2) := by
  have k : G.M y x = 0 := by rwa [G.M_symm]
  exact le_trans (add_le_add (loss G ht h hl) (loss G ht k (L := L) (by linarith)))
    (subI_two G ht h (f := fun i => (G.o i - 1/3)^2) (fun _ => sq_nonneg _))

def localCost (x : V) := I G.w fun y => I G.w (G.cut x y)

lemma cost {x y : V} (h : G.M x y = 0) (t : G.Multipartite) :
    (board G t h).D (wt G x) (wt G y) ≤ I (wt G x) (fun i => localCost G i) := by
  apply mono (wt_nn G x)
  intro i
  refine le_trans ?_ (subI_le G y (f := fun j => I G.w (G.cut i j))
    (fun j => pos G.hw (G.cut_nonneg i j)))
  apply mono (wt_nn G y)
  intro j
  exact subI_le G x (G.cut_nonneg i j)

include ht in
lemma cost_total {x y : V} (h : G.M x y = 0) :
    (board G ht h).D (wt G x) (wt G y) +
      (board G ht h).flip.D (wt G y) (wt G x) ≤ G.D := by
  have k : G.M y x = 0 := by rwa [G.M_symm]
  exact le_trans (add_le_add (cost G h ht) (cost G k ht))
    (subI_two G ht h (f := localCost G) fun i =>
      pos G.hw fun j => pos G.hw (G.cut_nonneg i j))

def f (t : ℝ) := t - t^2
lemma increasing {t u : ℝ} (h : t ≤ u) (k : u ≤ 1/3) : f t ≤ f u := by
  unfold f
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-u-t by linarith)]

include ht in
lemma one_part {x : V} {t : ℝ} (h : t ≤ 1/3)
    (hs : ∀ i, G.M x i = 0 → G.b i ≤ t) :
    I G.w (fun i => f (G.b i)) ≤ G.b x * f (G.b x) + (1 - G.b x) * f t := by
  have e : I G.w (fun i => f (G.b i)) ≤
      I G.w (fun i => G.M x i * (f (G.b x) - f t) + f t) := by
    apply mono G.hw
    intro i
    rcases dich G x i with a|a
    · rw [a,zero_mul,zero_add]
      exact increasing (hs i a) h
    · rw [same G ht a,a,one_mul,sub_add_cancel]
  rw [addI, Board.pull, G.I_const] at e
  unfold b at *
  linarith

include ht in
lemma rest {x y : V} (h : G.M x y = 0) {c : ℝ}
    (hc : c = 1 - G.b x - G.b y) (hc' : c ≤ 1/3) :
    I G.w (fun i => f (G.b i)) ≤
      G.b x * f (G.b x) + G.b y * f (G.b y) + c * f c := by
  have e : I G.w (fun i => f (G.b i)) ≤
      I G.w (fun i => G.M x i * (f (G.b x) - f c) +
        G.M y i * (f (G.b y) - f c) + f c) := by
    apply mono G.hw
    intro i
    rcases dich G x i with a|a
    · rw [a,zero_mul,zero_add]
      rcases dich G y i with k|k
      · rw [k,zero_mul,zero_add]
        exact increasing (by linarith [triple G ht h a k]) hc'
      · rw [same G ht k,k,one_mul,sub_add_cancel]
    · have k : G.M y i = 0 := by linarith [sep G ht h i, G.M_nonneg y i]
      rw [same G ht a,a,k,zero_mul,add_zero,one_mul,sub_add_cancel]
  rw [addI, addI, Board.pull, Board.pull, G.I_const] at e
  change _ ≤ G.b x * _ + G.b y * _ + _ at e
  linarith [congrArg (fun t => t * f c) hc]

lemma small {a : ℝ} (h : 1/3 ≤ a) :
    a * f a + (1-a) * f (2/3-a) ≤ 2/9 := by
  have z := increasing (show 2/3-a ≤ 1/3 by linarith) (le_refl _)
  unfold f at z ⊢
  linarith

lemma three (a b : ℝ) :
    a * f a + b * f b + (1-a-b) * f (1-a-b) =
      2/9 + 3*(a-1/3)*(b-1/3)*(a+b-2/3) := by
  unfold f
  ring


lemma direct (h : I G.w (fun i => f (G.b i)) ≤ 2/9) : G.p ≤ 5/9 := by
  unfold f at h
  have z := pos G.hw (fun i => sq_nonneg (G.o i - 1/3))
  linarith [G.budget,G.D_nonneg]

include ht in
/-- Conditional stability for any two heavy parts, with no assumption on
the number or relative sizes of the remaining parts. -/
theorem heavy {x y : V} (h : G.M x y = 0) (hx : 1/3 < G.b x)
    (hy : 1/3 < G.b y) :
    G.p + 3/4*(G.b x+G.b y-2/3)*(G.b x-G.b y)^2 ≤ 5/9 := by
  let u := G.b x - 1/3
  let v := G.b y - 1/3
  let W := I G.w (fun i => (G.o i - 1/3)^2)
  have hu : 0 < u := sub_pos.mpr hx
  have hv : 0 < v := sub_pos.mpr hy
  have eq : u + v = G.b x + G.b y - 2/3 := by unfold u v; ring
  have t := rest G ht h (c := 1-G.b x-G.b y) rfl (by linarith)
  rw [three] at t
  unfold f at t
  have e : G.p ≤ 5/9 + 3*u*v*(u+v) - 3*W -
      6*((board G ht h).D (wt G x) (wt G y) +
        (board G ht h).flip.D (wt G y) (wt G x)) := by
    unfold W u v
    linarith [G.budget, cost_total G ht h]
  have q := (board G ht h).two_heavy (wt_nn G x) (wt_nn G y)
    (u := u) (v := v) (add_pos hu hv)
    (by rw [mass_eq,eq];linarith [pair G ht h])
    (by rw [mass_eq,eq];linarith [pair G ht h])
    (loss_total G ht h eq) e
  rwa [eq, show u-v=G.b x-G.b y by unfold u v;ring] at q

include ht in
lemma large_pair {x y : V} (h : G.M x y = 0) (hx : 1/3 < G.b x)
    (l : 2/3 < G.b x + G.b y) : G.p ≤ 5/9 := by
  rcases le_or_gt (G.b y) (1/3) with k|k
  · apply direct
    have t := rest G ht h (c := 1-G.b x-G.b y) rfl (by linarith)
    rw [three] at t
    have z := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (sub_nonneg.mpr hx.le))
          (sub_nonpos.mpr k)) (sub_nonneg.mpr l.le)
    exact t.trans (add_le_of_nonpos_right z)
  · linarith [heavy G ht h hx k, mul_nonneg (sub_nonneg.mpr l.le)
      (sq_nonneg (G.b x - G.b y))]

end Parts

/-- Complete multipartite orientations satisfy the 5/9 inequality with
arbitrary permissible fractional face deletions, including directed squares. -/
theorem multipartite_bound (ht : G.Multipartite) : G.p ≤ 5/9 := by
  classical
  by_cases low : ∀ i, G.b i ≤ 1/3
  · exact G.dense ((mono G.hw low).trans_eq (G.I_const (1/3)))
  push_neg at low
  obtain ⟨x,hx⟩ := low
  by_cases sml : ∀ i, G.M x i = 0 → G.b i ≤ 2/3-G.b x
  · exact Parts.direct G ((Parts.one_part G ht (by linarith) sml).trans (Parts.small hx.le))
  push_neg at sml
  obtain ⟨y,h,k⟩ := sml
  exact Parts.large_pair G ht h hx (by linarith)

#print axioms Parts.heavy
#print axioms multipartite_bound

end
end GeneralizedFDF.Model
