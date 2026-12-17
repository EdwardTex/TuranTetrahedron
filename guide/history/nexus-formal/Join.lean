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
def bound : ℝ := 55742/100000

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
