import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Splice
variable {X Y : Type}

def Free (A : X → X → X → Prop) :=
  ∀ a b c d, A a b c → A a b d → A a c d → A b c d → False

def Allows (A : X → X → X → Prop) (L : X → X → Prop) :=
  ∀ a b c, A a b c → L a b → L a c → L b c → False

def join (A : X → X → X → Prop) (B : Y → Y → Y → Prop)
    (L : X → X → Prop) (R : Y → Y → Prop) (O : X → Prop) :
    Sum X Y → Sum X Y → Sum X Y → Prop
  | .inl a, .inl b, .inl c => A a b c
  | .inr a, .inr b, .inr c => B a b c
  | .inl a, .inl b, .inr _ => L a b
  | .inl a, .inr _, .inl b => L a b
  | .inr _, .inl a, .inl b => L a b
  | .inl a, .inr b, .inr c => O a ∧ R b c
  | .inr b, .inl a, .inr c => O a ∧ R b c
  | .inr b, .inr c, .inl a => O a ∧ R b c

theorem legal {A : X → X → X → Prop} {B : Y → Y → Y → Prop}
    {L : X → X → Prop} {R : Y → Y → Prop} {O : X → Prop}
    (ha : Free A) (hb : Free B) (hl : Allows A L) (hr : Allows B R)
    (ho : ∀ a b, O a → O b → L a b → False) : Free (join A B L R O) := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [join] <;> intro f g h k
  · exact ha _ _ _ _ f g h k
  · exact hl _ _ _ f g h k
  · exact hl _ _ _ g f h k
  · exact ho _ _ h.1 k.1 f
  · exact hl _ _ _ h f g k
  · exact ho _ _ g.1 k.1 f
  · exact ho _ _ f.1 k.1 g
  · exact hr _ _ _ k f.2 g.2 h.2
  · exact hl _ _ _ k f g h
  · exact ho _ _ g.1 h.1 f
  · exact ho _ _ f.1 h.1 g
  · exact hr _ _ _ h f.2 g.2 k.2
  · exact ho _ _ f.1 g.1 h
  · exact hr _ _ _ g f.2 h.2 k.2
  · exact hr _ _ _ f g.2 h.2 k.2
  · exact hb _ _ _ _ f g h k

noncomputable section
def bound : ℝ := 55735/100000

theorem constant_test {p l : ℝ} (hp : 5/9 ≤ p)
    (h : p+3*(17/500)*l ≤ bound*(1+3*(17/500)+3*(17/500)^2)) :
    l < 59466/100000 := by
  unfold bound at h
  linarith

theorem compact {p l c u : ℝ} (hu : 0 < u) (hc : c < 1) (hl : u < l)
    (h : ∀ t : ℝ, 0 ≤ t → p+3*t*l+(3*c*t^2+t^3)*u ≤ u*(1+t)^3) :
    3*(l-u)^2 ≤ 4*u*(1-c)*(u-p) := by
  have hk : 0 < 1-c := by linarith
  have he := h ((l-u)/(2*u*(1-c))) (div_nonneg (sub_nonneg.mpr hl.le) (by positivity))
  have f : ∀ t : ℝ, p+3*t*l+(3*c*t^2+t^3)*u ≤ u*(1+t)^3 →
      p+3*t*(l-u)-3*u*(1-c)*t^2 ≤ u := by
    intros; linarith
  have h' := f _ he
  set t := (l-u)/(2*u*(1-c))
  have eq : t * (2*u*(1-c)) = l-u := div_mul_cancel₀ _ (by positivity)
  have ht : p + 3*u*(1-c)*t^2 ≤ u := by
    linarith only [h',congrArg (fun z : ℝ => 3*t*z) eq]
  rw [← eq]
  calc
    _ = 4*u*(1-c)*(3*u*(1-c)*t^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)

theorem sharp_family (t : ℝ) :
    let x := (1-2*t)/3
    let y := (1+t)/3
    let p := 6*x*y*y+3*(x^2*y+y^2*y+y^2*x)
    let l := 2*y*(x+y)+y^2
    p+3*t*l+3*t^2*y=5/9*(1+t)^3 := by
  dsimp
  ring

def Test (p l c : ℝ) := ∀ t : ℝ, 0 ≤ t →
  p + 3*t*l + 3*t^2*c ≤ bound*(1+t)^3


-- Table
theorem high {p l c : ℝ} (ht : Test p l c) (hc : 1/5 ≤ c) (lo : 9/100 ≤ l-5/9)
    (hi : l-5/9 ≤ 4/9) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  by_cases h : l-5/9 ≤ 15/100
  · have hi := h
    have e := ht (3/25) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have lo : 15/100 ≤ l-5/9 := by linarith
  by_cases hh : l-5/9 ≤ 23/100
  · have hi := hh
    have e := ht (1/5) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have lo : 23/100 ≤ l-5/9 := by linarith
  have e := ht (3/10) (by norm_num)
  unfold bound at e
  linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem tier0 {p l c : ℝ} (ht : Test p l c) (hc : (1/5) ≤ c)
    (lo : (37/625) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (19/250) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier1 {p l c : ℝ} (ht : Test p l c) (hc : (1/4) ≤ c)
    (lo : (97/2000) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (71/1000) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier2 {p l c : ℝ} (ht : Test p l c) (hc : (1/3) ≤ c)
    (lo : (893/25000) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (139/2000) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier3 {p l c : ℝ} (ht : Test p l c) (hc : (2/5) ≤ c)
    (lo : (139/5000) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (73/1000) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier4 {p l c : ℝ} (ht : Test p l c) (hc : (1/2) ≤ c)
    (lo : (213/12500) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (91/1000) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier5 {p l c : ℝ} (ht : Test p l c) (hc : (11/20) ≤ c)
    (lo : (7/625) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (29/250) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier6 {p l c : ℝ} (ht : Test p l c) (hc : (3/5) ≤ c)
    (lo : (19/5000) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (43/250) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)

theorem tier7 {p l c : ℝ} (ht : Test p l c) (hc : (31/50) ≤ c)
    (lo : (0/1) ≤ l-5/9) (hl : l ≤ 1) : 27*(l-5/9)^2 < 20*(5/9-p) := by
  rcases le_total (l-5/9) (9/100) with hi|hi
  · have e := ht (26/125) (by norm_num)
    unfold bound at e
    linarith only [e,hc,lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  · exact high ht (by linarith) hi (by linarith)
end
#print axioms legal
#print axioms constant_test
#print axioms compact
#print axioms sharp_family
#print axioms high
#print axioms tier0
#print axioms tier1
#print axioms tier2
#print axioms tier3
#print axioms tier4
#print axioms tier5
#print axioms tier6
#print axioms tier7
end Splice

namespace Splice
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]
def av (w f : X → ℝ) := ∑ i, w i * f i
theorem plus (w f g : X → ℝ) :
    av w (fun i => f i + g i) = av w f + av w g := by
  simp [av,mul_add,Finset.sum_add_distrib]
theorem left (w : X → ℝ) (s : ℝ) (f : X → ℝ) :
    av w (fun i => s * f i) = s * av w f := by
  simp only [av,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)
theorem right (w : X → ℝ) (f : X → ℝ) (s : ℝ) :
    av w (fun i => f i * s) = av w f * s := by
  simp only [av,Finset.sum_mul,mul_assoc]
theorem con {w : X → ℝ} (hw : ∑ i, w i = 1) (s : ℝ) :
    av w (fun _ => s) = s := by simp only [av,← Finset.sum_mul,hw,one_mul]
def mix (w : X → ℝ) (v : Y → ℝ) (t : ℝ) : Sum X Y → ℝ :=
  Sum.elim w (fun i => t*v i)
theorem splitAv (w : X → ℝ) (v : Y → ℝ) (t : ℝ) (f : Sum X Y → ℝ) :
    av (mix w v t) f = av w (fun i => f (.inl i)) + t * av v (fun i => f (.inr i)) := by
  simp only [av,Fintype.sum_sum_type,mix,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,mul_assoc]
open scoped Classical
def ind (p : Prop) : ℝ := if p then 1 else 0
theorem both (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> simp [ind,hp]
def tri (w : X → ℝ) (A : X → X → X → Prop) :=
  av w fun i => av w fun j => av w fun k => ind (A i j k)
def pair (w : X → ℝ) (L : X → X → Prop) :=
  av w fun i => av w fun j => ind (L i j)
theorem count (A : X → X → X → Prop) (B : Y → Y → Y → Prop)
    (L : X → X → Prop) (R : Y → Y → Prop) (O : X → Prop)
    {w : X → ℝ} {v : Y → ℝ} (hv : ∑ i, v i = 1) (t : ℝ) :
    tri (mix w v t) (join A B L R O) =
      tri w A + 3*t*pair w L + 3*t^2*av w (fun i => ind (O i))*pair v R + t^3*tri v B := by
  simp only [tri,pair,splitAv,join,both,plus,con hv,left,right]
  ring
#print axioms count
end
end Splice

namespace Splice
noncomputable section
open scoped Classical
variable {X : Type} [Fintype X]
def singled (A : X → X → X → Prop) (L : X → X → Prop) (O : X → Prop) :=
  join A (fun (_ _ _ : Unit) => False) L (fun _ _ => True) O

theorem one_test (A : X → X → X → Prop) (L : X → X → Prop) (O : X → Prop)
    (ha : Free A) (hl : Allows A L) (ho : ∀ a b, O a → O b → L a b → False)
    (w : X → ℝ) (hw : ∑ i, w i = 1) (hw0 : ∀ i, 0 ≤ w i)
    (limit : Free (singled A L O) → ∀ m : Sum X Unit → ℝ, (∀ i, 0 ≤ m i) →
      tri m (singled A L O) ≤ bound * (∑ i, m i)^3) :
    Test (tri w A) (pair w L) (av w fun i => ind (O i)) := by
  intro t ht
  have hf : Free (singled A L O) :=
    legal ha (by intro _ _ _ _ h; exact False.elim h) hl (by intro _ _ _ h; exact False.elim h) ho
  let v := fun (_ : Unit) => (1:ℝ)
  have hv : ∑ i, v i = 1 := by simp [v]
  have hp : ∀ i, 0 ≤ mix w v t i := by
    intro i
    cases i with
    | inl x => exact hw0 x
    | inr y => exact mul_nonneg ht zero_le_one
  have hm : ∑ i, mix w v t i = 1+t := by
    simp [mix,Fintype.sum_sum_type,hw,v]
  have h := limit hf _ hp
  rw [hm] at h
  unfold singled at h
  rw [count _ _ _ _ _ hv t] at h
  have e : tri v (fun _ _ _ => False) = 0 := by simp [tri,av,v,ind]
  have k : pair v (fun _ _ => True) = 1 := by simp [pair,av,v,ind]
  rw [e,k] at h
  linarith only [h]
#print axioms one_test
end
end Splice

namespace Splice
variable {X Y : Type}
def weave (A : X → X → X → Prop) (B : Y → Y → Y → Prop)
    (L : Y → X → X → Prop) (T : Y → Y → X → Prop) :
    Sum X Y → Sum X Y → Sum X Y → Prop
  | .inl a, .inl b, .inl c => A a b c
  | .inr i, .inr j, .inr k => B i j k
  | .inl a, .inl b, .inr i => L i a b
  | .inl a, .inr i, .inl b => L i a b
  | .inr i, .inl a, .inl b => L i a b
  | .inl a, .inr i, .inr j => T i j a
  | .inr i, .inl a, .inr j => T i j a
  | .inr i, .inr j, .inl a => T i j a

theorem weave_free {A : X → X → X → Prop} {B : Y → Y → Y → Prop}
    {L : Y → X → X → Prop} {T : Y → Y → X → Prop}
    (ha : Free A) (hb : Free B) (hl : ∀ i, Allows A (L i))
    (ht : ∀ i j a b, L i a b → L j a b → T i j a → T i j b → False)
    (hb' : ∀ a i j k, B i j k → T i j a → T i k a → T j k a → False) :
    Free (weave A B L T) := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [weave] <;> intro f g h k
  · exact ha _ _ _ _ f g h k
  · exact hl _ _ _ _ f g h k
  · exact hl _ _ _ _ g f h k
  · exact ht _ _ _ _ f g h k
  · exact hl _ _ _ _ h f g k
  · exact ht _ _ _ _ f h g k
  · exact ht _ _ _ _ g h f k
  · exact hb' _ _ _ _ k f g h
  · exact hl _ _ _ _ k f g h
  · exact ht _ _ _ _ f k g h
  · exact ht _ _ _ _ g k f h
  · exact hb' _ _ _ _ h f g k
  · exact ht _ _ _ _ h k f g
  · exact hb' _ _ _ _ g f h k
  · exact hb' _ _ _ _ f g h k
  · exact hb _ _ _ _ f g h k

noncomputable section
variable [Fintype X] [Fintype Y]
theorem exAv (w : X → ℝ) (v : Y → ℝ) (f : X → Y → ℝ) :
    av w (fun i => av v (f i)) = av v (fun j => av w (fun i => f i j)) := by
  simp only [av,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem weave_count (w : X → ℝ) (v : Y → ℝ) (t : ℝ)
    (A : X → X → X → Prop) (B : Y → Y → Y → Prop)
    (L : Y → X → X → Prop) (T : Y → Y → X → Prop) :
    tri (mix w v t) (weave A B L T) =
    tri w A + 3*t*av v (fun i => pair w (L i)) +
    3*t^2*av v (fun i => av v (fun j => av w fun a => ind (T i j a))) +
    t^3*tri v B := by
  simp only [tri,pair,splitAv,weave,plus,left]
  have e : ∀ a, av w (fun b => av v (fun i => ind (L i a b))) =
      av v (fun i => av w (fun b => ind (L i a b))) :=
    fun a => exAv w v (fun b i => ind (L i a b))
  have f : ∀ i, av w (fun a => av v (fun j => ind (T i j a))) =
      av v (fun j => av w (fun a => ind (T i j a))) :=
    fun i => exAv w v (fun a j => ind (T i j a))
  simp only [e,exAv w v (fun a i => av w (fun b => ind (L i a b))),
    exAv w v (fun a i => av v (fun j => ind (T i j a))),f]
  ring

/-- The lost mass in the old table is measured against exactly the same
    two-colour sampling scheme, so the terms using at most one new slot cancel. -/
theorem exchange (w : X → ℝ) (v : Y → ℝ)
    (A : X → X → X → Prop) (B B' : Y → Y → Y → Prop)
    (L : Y → X → X → Prop) (T T' : Y → Y → X → Prop) :
    tri (mix w v 1) (weave A B' L T') - tri (mix w v 1) (weave A B L T) =
    3*(av v (fun i => av v (fun j => av w fun a => ind (T' i j a))) -
       av v (fun i => av v (fun j => av w fun a => ind (T i j a)))) +
    tri v B' - tri v B := by
  rw [weave_count,weave_count]
  ring

theorem cubic {p g r u : ℝ} (hg : 0 < g) (hr : r ≤ p)
    (cap : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      p + 3*s^2*(1-s)*g + s^3*(r-p) ≤ u) :
    4*g^3 ≤ (u-p)*(3*g+p-r)^2 := by
  let d := 3*g+p-r
  have hd : 0 < d := by unfold d; linarith
  let s := 2*g/d
  have he : s*d = 2*g := div_mul_cancel₀ _ hd.ne'
  have hh := cap s (by unfold s; positivity)
    (by unfold s; rw [div_le_iff₀ hd]; unfold d; linarith)
  have hx : s^2*g ≤ u-p := by
    have hz := congrArg (fun z : ℝ => s^2*z) he
    change s^2*(s*d) = s^2*(2*g) at hz
    unfold d at hz
    linarith only [hz,hh]
  calc
    4*g^3 = (2*g)^2*g := by ring
    _ = (s*d)^2*g := by rw [he]
    _ = s^2*g*d^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (sq_nonneg d)
end
#print axioms weave_free
#print axioms exAv
#print axioms weave_count
#print axioms exchange
#print axioms cubic
end Splice


namespace Switch
open Splice
variable {X : Type}
def proj : Sum X X → X := Sum.elim id id
def edit (J T : X → X → Prop) : Sum X X → Sum X X → Prop
  | .inl i, .inl j => J i j
  | .inl a, .inr i => T i a
  | .inr i, .inl a => T i a
  | .inr _, .inr _ => False

theorem legal {H : X → X → X → Prop} {J T : X → X → Prop}
    (hc : ∀ x y z, H x y z → H z x y) (hs : ∀ x y z, H x y z → H y x z)
    (hj : Allows H J)
    (ht : ∀ i a b, H i a b → J a b → T i a → T i b → False) :
    Allows (fun x y z => H (proj x) (proj y) (proj z)) (edit J T) := by
  intro x y z
  cases x <;> cases y <;> cases z <;>
    simp only [proj,Sum.elim_inl,Sum.elim_inr,id_eq,edit] <;> intro h f g k
  · exact hj _ _ _ h f g k
  · exact ht _ _ _ (hc _ _ _ h) f g k
  · exact ht _ _ _ (hs _ _ _ h) g f k
  · exact k
  · exact ht _ _ _ h k f g
  · exact g
  · exact f
  · exact f

noncomputable section
variable [Fintype X]
def cross (w v : X → ℝ) (J : X → X → Prop) :=
  av w fun i => av v fun j => ind (J i j)
theorem exchange (w v : X → ℝ) (J T : X → X → Prop) (js : ∀ i j, J i j ↔ J j i) :
    pair (mix w v 1) (edit J T) - pair (w+v) J =
    2*(cross v (w+v) T - cross v (w+v) J) + pair v J - 2*pair v T := by
  have wp (f : X → ℝ) : av (w+v) f = av w f + av v f := by
    simp [av, add_mul, Finset.sum_add_distrib]
  have zero : av v (fun _ => av v (fun _ => ind False)) = 0 := by simp [av,ind]
  have flip : av w (fun i => av v (fun j => ind (J i j))) =
      av v (fun i => av w (fun j => ind (J i j))) := by
    rw [exAv w v (fun i j => ind (J i j))]
    exact congrArg (av v) (funext fun i => congrArg (av w)
       (funext fun j => congrArg ind (propext (js j i))))
  simp only [pair,cross,splitAv,edit,wp,one_mul,plus,zero,
    exAv w v (fun i j => ind (T j i)),flip]
  ring

theorem loss {s k e l cap f : ℝ} (_hs : 0 < s)
    (budget : f ≤ cap)
    (gain : 2*(-s*e) + k*(k-1)*s^2 - 2*k*s^2 ≤ f-l) :
    k*(k-3)*s^2 ≤ cap-l + 2*s*e := by linarith only [budget,gain]

theorem no_four {s e : ℝ} (hs : 0 < s) (h : 4*(4-3)*s^2 ≤ 2*s*e) :
    2*s ≤ e := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [h]

theorem triangle {x y z : ℝ} (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
    (h : 6 ≤ x+y+z) : x=2 ∧ y=2 ∧ z=2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem two {x y : ℝ} (hx : x = 0) (hy : y ≤ 2)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2*a*b ≤ x*a^2+y*b^2) : False := by
  linarith only [hx,hy,h 2 1 (by norm_num) (by norm_num)]
end
#print axioms legal
#print axioms exchange
#print axioms loss
#print axioms no_four
#print axioms triangle
#print axioms two
end Switch


namespace Switch
open Splice
noncomputable section
open scoped Classical
variable {X : Type} [Fintype X]

def takePart (S : Finset X) (s : ℝ) (i : X) := if i ∈ S then s else 0
theorem part (S : Finset X) (s : ℝ) (f : X → ℝ) :
    av (takePart S s) f = s * ∑ i ∈ S, f i := by
  simp only [av,takePart,ite_mul,zero_mul,← Finset.sum_filter]
  simp [Finset.mul_sum]

theorem clique_loss {S : Finset X} {s : ℝ} (hs : 0 < s)
    (w : X → ℝ) (J T : X → X → Prop) (js : ∀ i j, J i j ↔ J j i)
    (cl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → J i j ∧ ¬ T i j)
    (cap : ℝ) (hc : pair (mix w (takePart S s) 1) (edit J T) ≤ cap) :
    let μ := w + takePart S s
    (S.card:ℝ)*(S.card-3)*s^2 ≤ cap - pair μ J +
      2*s*∑ i ∈ S, (av μ (fun a => ind (J i a)) - av μ (fun a => ind (T i a))) := by
  let v := takePart S s
  let μ := w + v
  let e := ∑ i ∈ S, (av μ (fun a => ind (J i a)) - av μ (fun a => ind (T i a)))
  have he : cross v μ T - cross v μ J = -(s*e) := by
    unfold cross v e
    rw [part,part,Finset.sum_sub_distrib]
    ring
  have lower (i : X) (hi : i ∈ S) : (S.card:ℝ)-1 ≤ ∑ j ∈ S, ind (J i j) := by
    have h : ∀ j ∈ S, 1 - (if i=j then (1:ℝ) else 0) ≤ ind (J i j) := by
      intro j hj
      by_cases ij : i = j
      · simp [ij,ind]; split <;> norm_num
      · simp [ij,ind,(cl i hi j hj ij).1]
    simpa [Finset.sum_sub_distrib,hi] using Finset.sum_le_sum h
  have upper (i : X) (hi : i ∈ S) : (∑ j ∈ S, ind (T i j)) ≤ 1 := by
    have h : ∀ j ∈ S, ind (T i j) ≤ (if i=j then (1:ℝ) else 0) := by
      intro j hj
      by_cases ij : i = j
      · simp [ij,ind]; split <;> norm_num
      · simp [ij,ind,(cl i hi j hj ij).2]
    simpa [hi] using Finset.sum_le_sum h
  have h₁ : (S.card:ℝ)*(S.card-1)*s^2 ≤ pair v J := by
    simp only [pair,v,part,← Finset.mul_sum]
    have h := Finset.sum_le_sum lower
    rw [Finset.sum_const,nsmul_eq_mul] at h
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
  have h₂ : pair v T ≤ (S.card:ℝ)*s^2 := by
    simp only [pair,v,part,← Finset.mul_sum]
    have h := Finset.sum_le_sum upper
    rw [Finset.sum_const,nsmul_eq_mul] at h
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s)]
  apply loss (e:=e) hs hc
  have eq := exchange w v J T js
  change pair (mix w v 1) (edit J T) - pair μ J =
    2 * (cross v μ T - cross v μ J) + pair v J - 2*pair v T at eq
  rw [he] at eq
  change _ ≤ pair (mix w v 1) (edit J T) - pair μ J
  linarith only [eq,h₁,h₂]

theorem forbid {S : Finset X} {s : ℝ} (hs : 0 < s) (hk : S.card = 4)
    (w : X → ℝ) (J T : X → X → Prop) (js : ∀ i j, J i j ↔ J j i)
    (cl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → J i j ∧ ¬ T i j)
    (hc : pair (mix w (takePart S s) 1) (edit J T) ≤ pair (w + takePart S s) J)
    (tie : ∀ i ∈ S, av (w+takePart S s) (fun a => ind (J i a)) =
                  av (w+takePart S s) (fun a => ind (T i a))) : False := by
  have h := clique_loss hs w J T js cl _ hc
  dsimp only at h
  have z := Finset.sum_eq_zero (s:=S) (fun i hi => sub_eq_zero.mpr (tie i hi))
  rw [hk,z] at h
  norm_num at h
  nlinarith [sq_pos_of_pos hs]
end
#print axioms part
#print axioms clique_loss
#print axioms forbid
end Switch


namespace Switch
open Splice
noncomputable section
variable {X : Type} [Fintype X]
def marked (x : Sum X X) : Prop := Sum.elim (fun _ => False) (fun _ => True) x
theorem mass (w v : X → ℝ) :
    av (mix w v 1) (fun i => ind (marked i)) = ∑ i, v i := by
  simp [av,ind,mix,marked,Fintype.sum_sum_type]

omit [Fintype X] in
theorem freeSet (J T : X → X → Prop) :
    ∀ i j, marked i → marked j → edit J T i j → False := by
  rintro (a|a) (b|b) <;> simp [marked,edit]

def Scenario (k s m : ℝ) := ∃ p l f : ℝ,
  5/9 ≤ p ∧ 5/9 ≤ l ∧ Test p f (k*s) ∧ k*(k-3)*s^2 ≤ f-l+2*s*k*m

theorem scenario (S : Finset X) {s : ℝ} (hs : 0 < s)
    (w : X → ℝ) (J T : X → X → Prop) (js : ∀ i j, J i j ↔ J j i)
    (cl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → J i j ∧ ¬ T i j)
    {p : ℝ} (hp : 5/9 ≤ p) (hl : 5/9 ≤ pair (w+takePart S s) J)
    (ht : Test p (pair (mix w (takePart S s) 1) (edit J T))
      (av (mix w (takePart S s) 1) (fun i => ind (marked i))))
    {m : ℝ} (hm : ∑ i ∈ S, (av (w+takePart S s) (fun a => ind (J i a)) -
        av (w+takePart S s) (fun a => ind (T i a))) = S.card*m) :
    Scenario S.card s m := by
  have hz : (∑ i, takePart S s i) = S.card*s := by
    have hz := part S s (fun _ => 1)
    simpa [av,mul_comm] using hz
  rw [mass,hz] at ht
  refine ⟨p,_,_,hp,hl,ht,?_⟩
  have h := clique_loss hs w J T js cl _ le_rfl
  dsimp only at h
  rw [hm] at h
  linarith only [h]
end
#print axioms mass
#print axioms freeSet
#print axioms scenario


theorem clique4_81 {m : ℝ} (h : Scenario 4 (81/1000) m) : 55/100000 < m := by
  obtain ⟨p,l,f,hp,hl,ht,he⟩ := h
  have b := ht (49/1000) (by norm_num)
  unfold bound at b
  linarith only [hp,hl,he,b]
#print axioms clique4_81

theorem clique4_90 {m : ℝ} (h : Scenario 4 (90/1000) m) : 1158/100000 < m := by
  obtain ⟨p,l,f,hp,hl,ht,he⟩ := h
  have b := ht (52/1000) (by norm_num)
  unfold bound at b
  linarith only [hp,hl,he,b]
#print axioms clique4_90

theorem clique4_100 {m : ℝ} (h : Scenario 4 (100/1000) m) : 2267/100000 < m := by
  obtain ⟨p,l,f,hp,hl,ht,he⟩ := h
  have b := ht (58/1000) (by norm_num)
  unfold bound at b
  linarith only [hp,hl,he,b]
#print axioms clique4_100

theorem clique5_60 {m : ℝ} (h : Scenario 5 (60/1000) m) : 1495/100000 < m := by
  obtain ⟨p,l,f,hp,hl,ht,he⟩ := h
  have b := ht (47/1000) (by norm_num)
  unfold bound at b
  linarith only [hp,hl,he,b]
#print axioms clique5_60

theorem clique6_50 {m : ℝ} (h : Scenario 6 (50/1000) m) : 2995/100000 < m := by
  obtain ⟨p,l,f,hp,hl,ht,he⟩ := h
  have b := ht (47/1000) (by norm_num)
  unfold bound at b
  linarith only [hp,hl,he,b]
#print axioms clique6_50

theorem clique10_30 {m : ℝ} (h : Scenario 10 (30/1000) m) : 5995/100000 < m := by
  obtain ⟨p,l,f,hp,hl,ht,he⟩ := h
  have b := ht (47/1000) (by norm_num)
  unfold bound at b
  linarith only [hp,hl,he,b]
#print axioms clique10_30
end Switch

namespace Switch
open Splice
noncomputable section
variable {X : Type} [Fintype X]

/-- An explicit end-to-end reduction for a heavy four-clique. The only
    upper-bound hypothesis concerns the specific enlarged table. -/
theorem heavy (S : Finset X) (hk : S.card = 4)
    (H : X → X → X → Prop) (hf : Free H)
    (hc : ∀ x y z, H x y z → H z x y) (hs : ∀ x y z, H x y z → H y x z)
    (J T : X → X → Prop) (js : ∀ i j, J i j ↔ J j i)
    (hj : Allows H J)
    (ht : ∀ i a b, H i a b → J a b → T i a → T i b → False)
    (cl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → J i j ∧ ¬ T i j)
    (w : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (norm : ∑ x, mix w (takePart S (1/10)) 1 x = 1)
    (hp : 5/9 ≤ tri (mix w (takePart S (1/10)) 1)
      (fun x y z => H (proj x) (proj y) (proj z)))
    (hl : 5/9 ≤ pair (w+takePart S (1/10)) J)
    (limit : let W := singled (fun x y z => H (proj x) (proj y) (proj z)) (edit J T) marked
             Free W → ∀ m, (∀ i, 0 ≤ m i) → tri m W ≤ bound * (∑ i, m i)^3) :
    let μ := w + takePart S (1/10)
    2267/100000 < (∑ i ∈ S, (av μ (fun a => ind (J i a)) -
      av μ (fun a => ind (T i a))))/4 := by
  let v := takePart S (1/10)
  let μ := w + v
  have hf' : Free (fun x y z => H (proj x) (proj y) (proj z)) :=
    fun a b c d => hf _ _ _ _
  have hn : ∀ x, 0 ≤ mix w v 1 x := by
    rintro (a|i)
    · exact hw a
    · simp only [mix,Sum.elim_inr,one_mul,v,takePart]
      split <;> norm_num
  have hx := one_test _ _ marked hf' (legal hc hs hj ht) (freeSet J T) _ norm hn limit
  let e := ∑ i ∈ S, (av μ (fun a => ind (J i a)) - av μ (fun a => ind (T i a)))
  have he : e = (S.card:ℝ)*(e/4) := by rw [hk]; push_cast; ring
  have a := scenario S (s:=1/10) (by norm_num) w J T js cl hp hl hx he
  rw [hk] at a
  push_cast at a
  apply clique4_100
  rw [show (100:ℝ)/1000 = 1/10 by norm_num]
  exact a
end
#print axioms heavy
end Switch
