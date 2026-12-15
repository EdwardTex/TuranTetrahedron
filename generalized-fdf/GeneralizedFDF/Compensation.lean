
/- Base -/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
namespace Pivot
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {A B : Type} [Fintype A] [Fintype B]

def short (d : ℝ) := max (1-d) 0
def scale (d : ℝ) := (max 1 d)⁻¹
lemma scale_ok (d : ℝ) : 0 ≤ scale d ∧ scale d ≤ 1 ∧
    scale d * d ≤ 1 ∧ scale d * d = 1 - short d := by
  have t : 1 ≤ max 1 d := le_max_left _ _
  have hn := inv_nonneg.mpr (show 0 ≤ max 1 d by linarith)
  have h := inv_mul_cancel₀ (show max 1 d ≠ 0 by linarith)
  unfold scale short
  refine ⟨hn, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [le_max_right (1:ℝ) d]
  · rcases le_total 1 d with a|a
    · rw [max_eq_right a, max_eq_right (by linarith : 1-d ≤ 0), sub_zero]
      exact inv_mul_cancel₀ (by linarith)
    · rw [max_eq_left a, max_eq_left (by linarith : 0 ≤ 1-d)]
      simp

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
lemma Icomm (w : A → ℝ) (u : B → ℝ) (f : A → B → ℝ) :
    I w (fun i => I u (f i)) = I u (fun j => I w fun i => f i j) := by
  simp only [I,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros
  ring

/-- A bipartite tournament. For x,z on the left and y on the right,
l x y z is the fraction deleted from path x → y → z. The other direction
uses r. The hit inequality covers every directed square. -/
structure Board (A B : Type) where
  p : A → B → ℝ
  q : B → A → ℝ
  l : A → B → A → ℝ
  r : B → A → B → ℝ
  bin : ∀ i j, (p i j = 1 ∧ q j i = 0) ∨ (p i j = 0 ∧ q j i = 1)
  ls : ∀ i j k, 0 ≤ l i j k ∧ l i j k ≤ p i j * q j k
  rs : ∀ i j k, 0 ≤ r i j k ∧ r i j k ≤ q i j * p j k
  hit : ∀ i j k m, p i j * q j k * (p k m * q m i) ≤
    l i j k + r j k m + l k m i + r m i j

namespace Board
variable (G : Board A B)
lemma pn (i : A) (j : B) : 0 ≤ G.p i j := by rcases G.bin i j with h|h <;> linarith
lemma qn (j : B) (i : A) : 0 ≤ G.q j i := by rcases G.bin i j with h|h <;> linarith
def flip : Board B A where
  p := G.q
  q := G.p
  l := G.r
  r := G.l
  bin := by intro i j; rcases G.bin j i with h|h <;> simp [h.1,h.2]
  ls := G.rs
  rs := G.ls
  hit := by
    intro i j k m
    linarith [G.hit j k m i]
def d (b : B → ℝ) (x : A) := I b (G.p x)
def H (a : A → ℝ) (b : B → ℝ) := I a fun x => short (G.d b x)
def V (a : A → ℝ) (b : B → ℝ) := I a fun x => short (G.d b x)^2
def D (a : A → ℝ) (b : B → ℝ) := I a fun x => I b fun y => I a (G.l x y)
def C (a : A → ℝ) (b : B → ℝ) (x : A) :=
  (I b fun y => I a (G.l x y)) + (I a fun z => I b fun y => G.l z y x) +
  (I b fun v => I b (G.r v x))
def inc (a : A → ℝ) (b : B → ℝ) (x : A) :=
  I b (fun y => G.q y x * short (G.flip.d a y))
def W (a : A → ℝ) (b : B → ℝ) (x z : A) :=
  I b (fun y => scale (G.flip.d a y) * (G.p x y * G.q y z - G.l x y z))
lemma cell (x z : A) (y v : B) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) :
    (g * (G.p x y * G.q y z - G.l x y z)) * (G.p z v * G.q v x) ≤
    G.r v x y * (g * G.q y z) + G.r y z v + G.p x y * G.l z v x := by
  have a := G.hit x y z v
  have b := G.ls x y z
  have c := (G.rs v x y).1
  have e := (G.rs y z v).1
  have f := (G.ls z v x).1
  have gp := mul_nonneg c hg
  have gE := mul_le_of_le_one_left e hg'
  have gF := mul_le_of_le_one_left f hg'
  have ga := mul_le_mul_of_nonneg_left a hg
  have t := mul_le_of_le_one_left (sub_nonneg.mpr b.2) hg'
  rcases G.bin x y with h|h <;> rcases G.bin z y with k|k <;>
    rcases G.bin z v with m|m <;> rcases G.bin x v with n|n <;>
    simp only [h.1,k.2,m.1,n.2,zero_mul,mul_zero,one_mul,mul_one,sub_zero] at a b t ga ⊢ <;>
    linarith

/- Path -/
variable {a : A → ℝ} {b : B → ℝ}
lemma pull (w : A → ℝ) (f : A → ℝ) (c : ℝ) :
    I w (fun i => f i * c) = I w f * c := by
  simp only [I, sum_mul,mul_assoc]
def over (a : A → ℝ) (b : B → ℝ) (x : A) :=
  I a fun z => G.W a b x z * I b (fun v => G.p z v * G.q v x)

lemma upper (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : A) (hx : G.d b x ≤ 1) :
    G.over a b x ≤ (I b fun v => I b (G.r v x)) + G.flip.D b a +
      (I a fun z => I b fun v => G.l z v x) := by
  let g := fun y => scale (G.flip.d a y)
  have h : G.over a b x ≤ I a fun z => I b fun v => I b fun y =>
      G.r v x y * (g y * G.q y z) + G.r y z v + G.p x y * G.l z v x := by
    apply mono ha
    intro z
    rw [← mulI]
    apply mono hb
    intro v
    unfold W
    rw [← pull]
    apply mono hb
    intro y
    exact G.cell x z y v (scale_ok _).1 (scale_ok _).2.1
  simp only [addI] at h
  refine le_trans h (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [Icomm a b]
    apply mono hb
    intro v
    rw [Icomm a b]
    apply mono hb
    intro y
    rw [mulI,mulI]
    exact mul_le_of_le_one_right (G.rs v x y).1 (scale_ok (G.flip.d a y)).2.2.1
  · simp only [flip,D]
    rw [Icomm a b]
    conv_lhs =>
      enter [2, v]
      rw [Icomm a b]
    rw [Icomm b b]
    apply le_of_eq
    congr 1
    funext y
    rw [Icomm b a]
  · apply mono ha
    intro z
    apply mono hb
    intro v
    rw [pull]
    exact mul_le_of_le_one_left (G.ls z v x).1 hx

lemma supply (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : A) :
    G.d b x ≤ (I a (G.W a b x)) + (G.flip.H b a - G.inc a b x) +
       (I b fun y => I a (G.l x y)) := by
  unfold W H inc d
  rw [Icomm a b,← subI,← addI,← addI]
  apply mono hb
  intro y
  let s := G.flip.d a y
  have h := scale_ok s
  have hq := mul_le_of_le_one_left (pos ha (fun z => (G.ls x y z).1)) h.2.1
  rw [mulI,subI,mulI]
  change G.p x y ≤ scale s * (G.p x y * s - I a (G.l x y)) +
    (short s - G.q y x * short s) + I a (G.l x y)
  rcases G.bin x y with k|k <;> rw [k.1,k.2] <;> linarith [h.2.2.2]

lemma lower (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : A) :
    I a (G.W a b x) ≤ G.over a b x + (1/4) *
      I a (fun z => max (1+G.d b x-G.d b z) 0 ^ 2) := by
  unfold over
  rw [← mulI,← addI]
  apply mono ha
  intro z
  have nn : 0 ≤ G.W a b x z := by
    apply pos hb
    intro y
    exact mul_nonneg (scale_ok _).1 (sub_nonneg.mpr (G.ls x y z).2)
  have uu : G.W a b x z ≤ I b (fun y => G.p x y * G.q y z) := by
    apply mono hb
    intro y
    exact le_trans (mul_le_of_le_one_left (sub_nonneg.mpr (G.ls x y z).2)
      (scale_ok _).2.1) (sub_le_self _ (G.ls x y z).1)
  have idt : (I b fun v => G.p z v * G.q v x) - (I b fun y => G.p x y * G.q y z) =
      G.d b z - G.d b x := by
    unfold d
    rw [← subI,← subI]
    congr 1
    funext i
    rcases G.bin x i with h|h <;> rcases G.bin z i with k|k <;> simp [h.1,h.2,k.1,k.2]
  let t := max (1+G.d b x-G.d b z) 0
  have hh : 1 + G.W a b x z - t ≤ I b (fun v => G.p z v * G.q v x) := by
    linarith [show 1+G.d b x-G.d b z ≤ t from le_max_left _ _]
  linarith [mul_le_mul_of_nonneg_left hh nn,sq_nonneg (2 * G.W a b x z - t)]

lemma pivot (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : A) (hx : G.d b x ≤ 1)
    (stat : short (G.d b x)^2 + 2 * G.C a b x ≤ 2 * G.inc a b x) :
    2 + 2 * G.d b x ^ 2 ≤ 4 * (G.flip.H b a + G.flip.D b a) +
      I a (fun z => max (1+G.d b x-G.d b z) 0 ^ 2) := by
  unfold C short at stat
  rw [max_eq_left (by linarith : 0 ≤ 1-G.d b x)] at stat
  linarith [G.upper ha hb x hx, G.lower ha hb x,G.supply ha hb x]
#print axioms pivot

/- Close -/

def mass (w : A → ℝ) := ∑ i, w i
def F (a : A → ℝ) (b : B → ℝ) :=
  G.V a b + G.flip.V b a + 2 * (G.D a b + G.flip.D b a)
def Stat (a : A → ℝ) (b : B → ℝ) (e : ℝ) :=
  ∀ x, 0 < a x → short (G.d b x)^2 + 2 * G.C a b x + e = 2 * G.inc a b x

lemma Cpos (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (x : A) :
    0 ≤ G.C a b x := by
  unfold C
  exact add_nonneg (add_nonneg (pos hb fun y => pos ha fun z => (G.ls x y z).1)
    (pos ha fun z => pos hb fun y => (G.ls z y x).1))
    (pos hb fun v => pos hb fun y => (G.rs v x y).1)
lemma Dpos (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ G.D a b := pos ha fun x => pos hb fun y => pos ha fun z => (G.ls x y z).1
lemma Vpos (ha : ∀ i, 0 ≤ a i) (b : B → ℝ) :
    0 ≤ G.V a b := pos ha fun _ => sq_nonneg _
lemma Hpos (ha : ∀ i, 0 ≤ a i) (b : B → ℝ) :
    0 ≤ G.H a b := pos ha fun _ => le_max_right _ _

lemma exists_low {e : ℝ} (he : 0 < e) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (mb : 1/2 ≤ mass b) (st : G.flip.Stat b a e) :
    ∃ x, 0 < a x ∧ G.d b x ≤ 1 := by
  obtain ⟨y,hy⟩ : ∃ y, 0 < b y := by
    by_contra! h
    unfold mass at mb
    linarith [sum_nonpos (s := univ) (fun y _ => h y)]
  by_contra! h
  have iz : G.flip.inc b a y = 0 := by
    unfold inc I
    apply sum_eq_zero
    intro x _
    rcases (ha x).eq_or_lt with j|j
    · rw [← j,zero_mul]
    have hy' := h x j
    change a x * (G.p x y * short (G.d b x)) = 0
    unfold short
    rw [max_eq_right (by linarith : 1-G.d b x ≤ 0),mul_zero,mul_zero]
  linarith [st y hy, G.flip.Cpos hb ha y, sq_nonneg (short (G.flip.d a y))]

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

/- Heavy -/
def Heavy (a : A → ℝ) (b : B → ℝ) :=
    ∃ f : A → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ 2 < I a f ∧
      I a (fun i => f i * G.d b i) ≤ 2 * I a f - 2

lemma build {e : ℝ} (he : 0 < e) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (mb : 1/2 ≤ mass b) (st : G.Stat a b e) (su : G.flip.Stat b a e)
    (bad : G.F a b < 1/4) (energy : 2*(G.H a b + G.flip.H b a) < 3/4) :
    G.Heavy a b := by
  obtain ⟨x, hx, hx1⟩ := G.exists_low he ha hb mb su
  let t := G.d b x
  have pk := G.pivot ha hb x hx1 (by linarith [st x hx])
  have va := G.Vpos ha b
  have vb := G.flip.Vpos hb a
  have da := G.Dpos ha hb
  have h0 := G.Hpos ha b
  unfold F at bad
  have small : 4 * (G.flip.H b a + G.flip.D b a) + G.V a b + 2*t*G.H a b < 2 := by
    have tt : t ≤ 1 := hx1
    linarith [mul_le_mul_of_nonneg_right tt h0]
  have tp : 0 < t := by
    have tn : 0 ≤ t := pos hb (G.pn x)
    by_contra! k
    have tz : t = 0 := by linarith
    change 2+2*t^2 ≤ _ + I a (fun z => max (1+t-G.d b z) 0 ^ 2) at pk
    rw [tz,add_zero] at pk
    rw [tz] at small
    unfold V short at small
    linarith
  let f := fun i => ramp t (G.d b i)
  let M := I a (fun i => (f i)^2)
  have eq : I a (fun z => max (1+t-G.d b z) 0 ^ 2) =
      G.V a b + 2*t*G.H a b + t^2*M := by
    simp_rw [fun z => (ramp_id tp (G.d b z)).1,addI,mulI]
    rfl
  change 2+2*t^2 ≤ _ + I a (fun z => max (1+t-G.d b z) 0 ^ 2) at pk
  rw [eq] at pk
  have mt : 2 < M := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  have f01 : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun _ => ramp_01 _ _
  have mn : M ≤ I a f := by
    apply mono ha
    intro i
    change (f i)^2 ≤ f i
    nlinarith [f01 i]
  refine ⟨f, f01, by linarith, ?_⟩
  have idt : I a (fun i => f i * G.d b i) = (1+t)*I a f - t*M - G.H a b := by
    unfold f
    simp_rw [fun i => (ramp_id tp (G.d b i)).2,subI,mulI]
    rfl
  rw [idt]
  have tt : t ≤ 1 := hx1
  linarith [mul_nonneg (sub_nonneg.mpr tt) (sub_nonneg.mpr mn)]

lemma impossible (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (l : G.Heavy a b) (r : G.flip.Heavy b a) : False := by
  obtain ⟨f,hf,h,hh⟩ := l
  obtain ⟨g,hg,k,kk⟩ := r
  have bound : I a f * I b g ≤ I a (fun i => f i * G.d b i) +
      I b (fun j => g j * G.flip.d a j) := by
    rw [← pull]
    unfold d
    simp only [← mulI]
    rw [Icomm b a, ← addI]
    apply mono ha
    intro i
    rw [← addI]
    apply mono hb
    intro j
    change f i * g j ≤ f i * G.p i j + g j * G.q j i
    rcases G.bin i j with t|t <;> rw [t.1,t.2] <;> nlinarith [hf i,hg j]
  linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr k)]

#print axioms build
#print axioms impossible

/- Energy -/
lemma Csum (a : A → ℝ) (b : B → ℝ) :
    I a (G.C a b) = 2*G.D a b + G.flip.D b a := by
  have s : (I a fun x => I a fun z => I b fun y => G.l z y x) = G.D a b := by
    rw [Icomm a a]
    unfold D
    congr 1
    funext z
    rw [Icomm]
  have r : (I a fun x => I b fun v => I b (G.r v x)) = G.flip.D b a := by
    rw [Icomm]
    rfl
  unfold C
  simp only [addI]
  rw [s,r]
  unfold D
  ring
lemma incSum (a : A → ℝ) (b : B → ℝ) :
    I a (G.inc a b) = G.flip.H b a - G.flip.V b a := by
  unfold inc
  rw [Icomm]
  unfold H V
  rw [← subI]
  congr 1
  funext y
  rw [pull]
  change G.flip.d a y * _ = _
  unfold short
  rcases le_total (G.flip.d a y) 1 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-G.flip.d a y)]
    ring
  · rw [max_eq_right (by linarith : 1-G.flip.d a y ≤ 0)]
    ring
lemma statSum {e : ℝ} (ha : ∀ i, 0 ≤ a i) (st : G.Stat a b e) :
    G.V a b + 2*(2*G.D a b + G.flip.D b a) + e * mass a =
      2*(G.flip.H b a-G.flip.V b a) := by
  have it : (I a fun x => short (G.d b x)^2 + 2*G.C a b x + e) =
      I a (fun x => 2*G.inc a b x) := by
    apply sum_congr rfl
    intro i _
    rcases (ha i).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    · exact congrArg (fun x => a i * x) (st i h)
  simp only [addI,mulI,Csum,incSum] at it
  have k : (I a fun _ => e) = e * mass a := by simp [I,mass,← sum_mul,mul_comm e]
  rw [k] at it
  exact it

def obj (e : ℝ) (a : A → ℝ) (b : B → ℝ) := G.F a b + e*(mass a + mass b)
lemma swap_obj (e : ℝ) (a : A → ℝ) (b : B → ℝ) :
    G.flip.obj e b a = G.obj e a b := by
  unfold obj F
  rw [show G.flip.flip = G from rfl]
  ring

theorem exclude {e : ℝ} (he : 0 < e) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ma : 1/2 ≤ mass a) (mb : 1/2 ≤ mass b)
    (st : G.Stat a b e) (su : G.flip.Stat b a e) :
    1/4 ≤ G.obj e a b := by
  by_contra! bad
  unfold obj at bad
  have ep := mul_nonneg he.le (show 0 ≤ mass a+mass b by linarith)
  have low : G.F a b < 1/4 := by linarith
  have sum := G.flip.statSum hb su
  rw [show G.flip.flip = G from rfl] at sum
  have energy : 2*(G.H a b + G.flip.H b a) < 3/4 := by
    unfold F at bad
    linarith [G.statSum ha st]
  have low' : G.flip.F b a < 1/4 := by
    unfold F at low ⊢
    rw [show G.flip.flip = G from rfl]
    linarith
  exact G.impossible ha hb (G.build he ha hb mb st su low energy)
    (G.flip.build he hb ha ma su st low' (by rw [add_comm];exact energy))
#print axioms exclude

/- Change -/
open Classical
def bump (a : A → ℝ) (x : A) (t : ℝ) (i : A) := a i + if i=x then t else 0
lemma bumpI (a f : A → ℝ) (x : A) (t : ℝ) :
    I (bump a x t) f = I a f + t*f x := by
  simp [I,bump,add_mul, sum_add_distrib,ite_mul]
lemma bumpM (a : A → ℝ) (x : A) (t : ℝ) :
    mass (bump a x t) = mass a + t := by simp [mass,bump,sum_add_distrib]
lemma diag (x : A) (y : B) : G.l x y x = 0 := by
  have h := G.ls x y x
  rcases G.bin x y with k|k <;> rw [k.1,k.2] at h <;> linarith
lemma Dmod (a : A → ℝ) (b : B → ℝ) (x : A) (t : ℝ) :
    G.D (bump a x t) b + G.flip.D b (bump a x t) =
      (G.D a b + G.flip.D b a) + t * G.C a b x := by
  unfold D C
  simp only [bumpI, addI, mulI,flip, G.diag]
  have z : (I b fun _ => (0:ℝ)) = 0 := by simp [I]
  simp only [mul_zero,z]
  ring

lemma lip (d t : ℝ) : short (d+t)^2 ≤ short d ^ 2 - 2*t*short d + t^2 := by
  unfold short
  rcases le_total d 1 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-d)]
    rcases le_total (d+t) 1 with k|k
    · rw [max_eq_left (by linarith : 0 ≤ 1-(d+t))]
      linarith
    · rw [max_eq_right (by linarith : 1-(d+t) ≤ 0)]
      nlinarith [sq_nonneg (1-d-t)]
  · rw [max_eq_right (by linarith : 1-d ≤ 0)]
    rcases le_total (d+t) 1 with k|k
    · rw [max_eq_left (by linarith : 0 ≤ 1-(d+t))]
      nlinarith [mul_nonneg (show 0 ≤ 1-(d+t) by linarith) (show 0 ≤ d-1 by linarith)]
    · rw [max_eq_right (by linarith : 1-(d+t) ≤ 0)]
      nlinarith [sq_nonneg t]

lemma Vmod (a : A → ℝ) (hb : ∀ i, 0 ≤ b i) (x : A) (t : ℝ) :
    G.flip.V b (bump a x t) ≤ G.flip.V b a - (2*t)*G.inc a b x + t^2*mass b := by
  have c : t^2*mass b = I b (fun _ => t^2) := by simp [I,mass,← sum_mul,mul_comm (t^2)]
  unfold V inc
  rw [c, ← mulI,← subI,← addI]
  apply mono hb
  intro y
  change short (I (bump a x t) (G.q y)) ^2 ≤ _
  rw [bumpI]
  rcases G.bin x y with h|h
  · rw [h.2,mul_zero,add_zero,zero_mul,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (sq_nonneg t)
  · rw [h.2,mul_one,one_mul]
    exact lip _ _

def slope (e : ℝ) (a : A → ℝ) (b : B → ℝ) (x : A) :=
  short (G.d b x)^2 + 2*G.C a b x + e - 2*G.inc a b x
lemma mod_obj (e : ℝ) (a : A → ℝ) (hb : ∀ i, 0 ≤ b i) (x : A) (t : ℝ) :
    G.obj e (bump a x t) b ≤ G.obj e a b + G.slope e a b x * t + mass b*t^2 := by
  have vm : G.V (bump a x t) b = G.V a b + t*short (G.d b x)^2 := bumpI a _ x t
  unfold slope obj F
  rw [vm, G.Dmod, bumpM]
  linarith [G.Vmod a hb x t]
#print axioms mod_obj

/- Station -/
def ok (w : A → ℝ) := (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 2) ∧ 1/2 ≤ mass w
lemma slope_hi {e : ℝ} (he : 0 < e) (ha : ok a) (hb : ok b) (x : A) (hx : 1 ≤ a x) :
    0 < G.slope e a b x := by
  have hz : G.inc a b x = 0 := by
    unfold inc I
    apply sum_eq_zero
    intro y _
    dsimp only
    rcases G.bin x y with h|h
    · rw [h.2,zero_mul,mul_zero]
    · have mx : 1 ≤ G.flip.d a y := by
        have hx' : 1 ≤ a x * G.q y x := by simpa [h.2]
        exact le_trans hx' (single_le_sum (f := fun i => a i * G.q y i)
          (fun i _ => mul_nonneg (ha.1 i) (G.qn y i)) (mem_univ x))
      unfold short
      rw [max_eq_right (by linarith : 1-G.flip.d a y ≤ 0),mul_zero,mul_zero]
  unfold slope
  linarith [G.Cpos ha.1 hb.1 x, sq_nonneg (short (G.d b x))]

lemma small_step {s m l : ℝ} (hs : 0 < s) (hm : 0 < m) (hl : 0 < l) :
    ∃ t, 0 < t ∧ t < l ∧ m*t < s := by
  let v := min l (s/m)
  have vp : 0 < v := lt_min hl (div_pos hs hm)
  have h1 : v ≤ l := min_le_left _ _
  have h2 : v ≤ s/m := min_le_right _ _
  exact ⟨v/2,by linarith,by linarith,by linarith [(le_div_iff₀ hm).mp h2]⟩
lemma ok_step (ha : ok a) (x : A) {t : ℝ} (h : 0 ≤ a x+t)
    (k : a x+t ≤ 2) (m : 1/2 ≤ mass a+t) : ok (bump a x t) := by
  unfold ok
  rw [bumpM]
  refine ⟨?_,?_,m⟩
  · intro i
    by_cases hi : i=x
    · simpa [bump,hi]
    · simpa [bump,hi] using ha.1 i
  · intro i
    by_cases hi : i=x
    · simpa [bump,hi]
    · simpa [bump,hi] using ha.2.1 i

lemma stationary {e : ℝ} (he : 0 < e) (ha : ok a) (hb : ok b)
    (ma : 1/2 < mass a) (mn : ∀ u, ok u → G.obj e a b ≤ G.obj e u b) :
    G.Stat a b e := by
  intro x hx
  apply sub_eq_zero.mp
  change G.slope e a b x = 0
  have bm : 0 < mass b := by linarith [hb.2.2]
  rcases lt_trichotomy (G.slope e a b x) 0 with s|s|s
  · have hx' : a x < 1 := lt_of_not_ge fun h => not_le_of_gt (G.slope_hi he ha hb x h) s.le
    obtain ⟨t,h,k,j⟩ := small_step (neg_pos.mpr s) bm zero_lt_one
    have v := mn _ (ok_step (t := t) ha x (by linarith) (by linarith) (by linarith))
    linarith [G.mod_obj e a hb.1 x t, mul_lt_mul_of_pos_right j h]
  · exact s
  · obtain ⟨t,h,k,j⟩ := small_step s bm (lt_min hx (sub_pos.mpr ma))
    obtain ⟨l,r⟩ := lt_min_iff.mp k
    have v := mn _ (ok_step (t := -t) ha x (by linarith) (by linarith [ha.2.1 x]) (by linarith))
    linarith [G.mod_obj e a hb.1 x (-t),mul_lt_mul_of_pos_right j h]
#print axioms stationary

/- Minimum -/
lemma tangent (ha : ∀ i, 0 ≤ a i) (b : B → ℝ) :
    3/4*mass a - I a (G.d b) ≤ G.V a b := by
  have k : 3/4*mass a = I a (fun _ => 3/4) := by simp [I,mass,← sum_mul,mul_comm (3/4:ℝ)]
  rw [k,← subI]
  apply mono ha
  intro i
  unfold short
  rcases le_total (G.d b i) 1 with h|h
  · rw [max_eq_left (by linarith : 0 ≤ 1-G.d b i)]
    nlinarith [sq_nonneg (G.d b i - 1/2)]
  · nlinarith [sq_nonneg (max (1-G.d b i) 0)]

lemma totals (a : A → ℝ) (b : B → ℝ) :
    I a (G.d b) + I b (G.flip.d a) = mass a * mass b := by
  unfold d
  rw [Icomm b a,← addI]
  have h (x : A) : I b (G.p x) + I b (fun y => G.q y x) = mass b := by
    rw [← addI]
    apply sum_congr rfl
    intro y _
    dsimp
    rcases G.bin x y with k|k <;> simp [k.1,k.2]
  change (I a fun x => I b (G.p x) + I b (fun y => G.q y x)) = _
  simp_rw [h]
  simp [I,mass,← sum_mul]

lemma interior {e : ℝ} (he : 0 < e) (ha : ok a) (hb : ok b)
    (bad : G.obj e a b < 1/4) : 1/2 < mass a := by
  by_contra! h
  have eq : mass a = 1/2 := le_antisymm h ha.2.2
  have ep := mul_nonneg he.le (show 0 ≤ mass a+mass b by linarith [hb.2.2])
  have z := G.totals a b
  rw [eq] at z
  unfold obj F at bad
  linarith [G.tangent ha.1 b,G.flip.tangent hb.1 a,G.Dpos ha.1 hb.1,G.flip.Dpos hb.1 ha.1,hb.2.2]

lemma compact_ok (U : Type) [Fintype U] : IsCompact {w : U → ℝ | ok w} := by
  have h : {w : U → ℝ | ok w} = Set.Icc (fun _ => (0:ℝ)) (fun _ => 2) ∩
      {w : U → ℝ | 1/2 ≤ mass w} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [h]
  apply isCompact_Icc.inter_right
  exact isClosed_le continuous_const (continuous_finset_sum _ fun i _ => continuous_apply i)

lemma obj_cont (e : ℝ) :
    Continuous (fun w : (A → ℝ) × (B → ℝ) => G.obj e w.1 w.2) := by
  unfold obj F V D mass short d I
  fun_prop

theorem minimum (ha : ok a) (hb : ok b) : 1/4 ≤ G.F a b := by
  by_contra! h
  have mm : 0 < mass a + mass b := by linarith [ha.2.2,hb.2.2]
  obtain ⟨e,he,_,hs⟩ := small_step (sub_pos.mpr h) mm zero_lt_one
  have cp := (compact_ok A).prod (compact_ok B)
  obtain ⟨⟨u,v⟩,hh,hmin⟩ := cp.exists_isMinOn ⟨(a,b),ha,hb⟩ (G.obj_cont e).continuousOn
  obtain ⟨hu,hv⟩ : ok u ∧ ok v := hh
  have low : G.obj e u v < 1/4 := by
    refine lt_of_le_of_lt (hmin (show (a,b) ∈ _ from ⟨ha,hb⟩)) ?_
    change G.obj e a b < _
    unfold obj
    linarith
  have low' : G.flip.obj e v u < 1/4 := by rwa [swap_obj]
  have st : G.Stat u v e := G.stationary he hu hv (G.interior he hu hv low)
    (fun z hz => hmin (show (z,v) ∈ _ from ⟨hz,hv⟩))
  have su : G.flip.Stat v u e := by
    refine G.flip.stationary he hv hu (G.flip.interior he hv hu low') ?_
    intro z hz
    rw [swap_obj,swap_obj]
    exact hmin (show (u,z) ∈ _ from ⟨hu,hz⟩)
  exact (not_le_of_gt low) (G.exclude he hu.1 hv.1 hu.2.2 hv.2.2 st su)
#print axioms minimum

/- Main -/
def trim (w : A → ℝ) := fun i => min (w i) 1
lemma trimpos (ha : ∀ i, 0 ≤ a i) (i : A) : 0 ≤ trim a i := le_min (ha i) zero_le_one
lemma trim_ok (ha : ∀ i, 0 ≤ a i) (ma : 1/2 ≤ mass a) : ok (trim a) := by
  refine ⟨trimpos ha, fun i => le_trans (min_le_right _ _) (by norm_num), ?_⟩
  by_cases k : ∀ i, a i ≤ 1
  · have eq : trim a = a := funext fun i => min_eq_left (k i)
    rwa [eq]
  push_neg at k
  obtain ⟨i,h⟩ := k
  have t : trim a i = 1 := min_eq_right h.le
  have s : trim a i ≤ mass (trim a) :=
    single_le_sum (f := trim a) (fun i _ => trimpos ha i) (mem_univ i)
  linarith

lemma trim_int {f g : A → ℝ} (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i)
    (le : ∀ i, f i ≤ g i) : I (trim a) f ≤ I a g := by
  apply sum_le_sum
  intro i _
  exact le_trans (mul_le_mul_of_nonneg_left (le i) (trimpos ha i))
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg i))

lemma trim_short (hb : ∀ i, 0 ≤ b i) (i : A) :
    short (G.d (trim b) i) = short (G.d b i) := by
  by_cases h : ∀ j, G.p i j = 1 → b j ≤ 1
  · have h' : G.d (trim b) i = G.d b i := by
      apply sum_congr rfl
      intro j _
      rcases G.bin i j with k|k
      · simp [trim,min_eq_left (h j k.1)]
      · simp [k.1]
    rw [h']
  push_neg at h
  obtain ⟨j,hj,k⟩ := h
  have p : 1 ≤ G.d (trim b) i := by
    have s := single_le_sum (f := fun y => trim b y * G.p i y)
      (fun y _ => mul_nonneg (trimpos hb y) (G.pn i y)) (mem_univ j)
    change trim b j * G.p i j ≤ G.d (trim b) i at s
    simpa only [trim,min_eq_right k.le,hj,mul_one] using s
  have q : G.d (trim b) i ≤ G.d b i := trim_int hb (G.pn i) (fun _ => le_rfl)
  unfold short
  rw [max_eq_right (by linarith : 1 - G.d (trim b) i ≤ 0),
      max_eq_right (by linarith : 1 - G.d b i ≤ 0)]

lemma trim_V (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    G.V (trim a) (trim b) ≤ G.V a b := by
  apply trim_int ha (fun _ => sq_nonneg _)
  intro i
  rw [trim_short G hb i]
lemma trim_D (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    G.D (trim a) (trim b) ≤ G.D a b := by
  apply trim_int ha (fun x => pos hb (fun y => pos ha (fun z => (G.ls x y z).1)))
  intro i
  apply trim_int hb (fun y => pos ha (fun z => (G.ls i y z).1))
  intro j
  exact trim_int ha (fun z => (G.ls i j z).1) fun _ => le_rfl

theorem unit_bound (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ma : 1/2 ≤ mass a) (mb : 1/2 ≤ mass b) : 1/4 ≤ G.F a b := by
  have h := G.minimum (trim_ok ha ma) (trim_ok hb mb)
  unfold F at h ⊢
  linarith [G.trim_V ha hb, G.flip.trim_V hb ha, G.trim_D ha hb, G.flip.trim_D hb ha]

def res (w : A → ℝ) (L : ℝ) := fun i => w i / L
def loss (a : A → ℝ) (b : B → ℝ) (L : ℝ) :=
  I a (fun i => (max (L-G.d b i) 0)^2)
lemma resI (w f : A → ℝ) (L : ℝ) : I (res w L) f = I w f / L := by
  simp only [I,res,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intros
  ring
lemma divI (w f : A → ℝ) (L : ℝ) : I w (fun i => f i / L) = I w f / L := by
  simp only [I,div_eq_mul_inv,sum_mul,mul_assoc]
lemma resV (a : A → ℝ) (b : B → ℝ) {L : ℝ} (h : 0 < L) :
    G.V (res a L) (res b L) = G.loss a b L / L^3 := by
  have eq (i : A) : short (G.d (res b L) i) = max (L-G.d b i) 0 / L := by
    unfold short d
    rw [resI]
    rcases le_total (I b (G.p i)) L with k|k
    · have le := (div_le_iff₀ h).mpr (show I b (G.p i) ≤ 1*L by linarith)
      rw [max_eq_left (sub_nonneg.mpr le),max_eq_left (sub_nonneg.mpr k),
        sub_div,div_self h.ne']
    · have le := (le_div_iff₀ h).mpr (show 1*L ≤ I b (G.p i) by linarith)
      rw [max_eq_right (sub_nonpos.mpr le),max_eq_right (sub_nonpos.mpr k),zero_div]
  unfold V loss
  simp_rw [eq,div_pow,resI,divI]
  simp only [div_eq_mul_inv,← inv_pow]
  ring
lemma resD (a : A → ℝ) (b : B → ℝ) (L : ℝ) :
    G.D (res a L) (res b L) = G.D a b / L^3 := by
  unfold D
  simp_rw [resI,divI]
  simp only [div_eq_mul_inv, mul_inv_rev,← inv_pow]
  ring

/-- Nonnegative vertex weights on each side, not normalized.
The two one-sided quadratic losses and twice the fractional
cover cost together are at least L³/4. -/
theorem compensation (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {L : ℝ} (h : 0 < L) (ma : L/2 ≤ mass a) (mb : L/2 ≤ mass b) :
    L^3/4 ≤ G.loss a b L + G.flip.loss b a L + 2*(G.D a b + G.flip.D b a) := by
  have m (w : A → ℝ) : mass (res w L) = mass w/L := by simp [mass,res,div_eq_mul_inv,sum_mul]
  have n (w : B → ℝ) : mass (res w L) = mass w/L := by simp [mass,res,div_eq_mul_inv,sum_mul]
  have t := G.unit_bound (a := res a L) (b := res b L)
    (fun i => div_nonneg (ha i) h.le) (fun i => div_nonneg (hb i) h.le)
    (by rw [m,le_div_iff₀ h];linarith) (by rw [n,le_div_iff₀ h];linarith)
  unfold F at t
  rw [G.resV _ _ h,G.flip.resV _ _ h,G.resD,G.flip.resD,
    ← add_div,← add_div,← mul_div_assoc,← add_div, le_div_iff₀ (by positivity : 0 < L^3)] at t
  linarith
#print axioms compensation

theorem two_heavy (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {u v V p : ℝ} (h : 0 < u+v)
    (ma : (u+v)/2 ≤ mass a) (mb : (u+v)/2 ≤ mass b)
    (loss_bound : G.loss a b (u+v) + G.flip.loss b a (u+v) ≤ V)
    (density : p ≤ 5/9 + 3*u*v*(u+v) - 3*V - 6*(G.D a b + G.flip.D b a)) :
    p + 3/4*(u+v)*(u-v)^2 ≤ 5/9 := by
  linarith [G.compensation ha hb h ma mb]
#print axioms two_heavy
end Board
end
end Pivot
