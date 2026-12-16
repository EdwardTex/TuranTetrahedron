import Pivot
noncomputable section
namespace Loom.Ridge
abbrev A := Option T
def matchA (a : A) (x : Mask) : Prop :=
  match a with
  | none => 0 < gap x.val
  | some i => m i = x.val
lemma assign (x : Mask) (hx : legal x.val = true) : ∃ a, matchA a x := by
  by_cases h : gap x.val = 0
  · obtain ⟨i,_,hi,li⟩ := realize x hx (by omega)
    obtain ⟨j,hj⟩ := exhaust i (li.trans h)
    exact ⟨some j,hj.trans hi⟩
  · exact ⟨none,show 0 < gap x.val by omega⟩
def irr : A → Int | some i => p i | none => 0
def bad : A → Int | some _ => 0 | none => 1
def vec (d : Dir) (k : T) : A → Int | some i => v d k i | none => 0
def gram (d : Dir) (i j : A) : Int := ∑ k, u d k * vec d k i * vec d k j
def cost (d : Dir) (i j : A) (s : V) : Int :=
  60-3*score d s + (if d = 0 then -12*irr i*irr j else 2*(irr i+irr j)) +
  48*(bad i+bad j)
def permit (i j : A) (s : V) : Bool :=
  match i,j with
  | some x,some y => m x &&& m y &&& pairs s == 0
  | _,_ => true
theorem allCells : ∀ (d : Dir) (i j : A) (s : V), permit i j s = true →
    gram d i j ≤ e d*cost d i j s := by native_decide
lemma turn (a b : A) (x y : Mask) (s : V) (hx : matchA a x) (hy : matchA b y)
    (hs : x.val &&& y.val &&& pairs s = 0) : permit a b s = true := by
  cases a <;> cases b <;> try rfl
  simp only [matchA] at hx hy
  simp [permit,hx,hy,hs]
lemma upper (d : Dir) (i j : A) (s : V) (h : permit i j s = true) :
    (∑ k, (u d k:ℝ)*(vec d k i:ℝ)*(vec d k j:ℝ)) ≤ (e d:ℝ) *
     (60-3*(score d s:ℝ) + (if d = 0 then -12*(irr i:ℝ)*(irr j:ℝ)
          else 2*((irr i:ℝ)+(irr j:ℝ))) + 48*((bad i:ℝ)+(bad j:ℝ))) := by
  have t : (gram d i j:ℝ) ≤ (e d:ℝ)*cost d i j s := by exact_mod_cast allCells d i j s h
  unfold gram cost at t
  by_cases he : d = 0 <;> simpa [he] using t

theorem pole (p q t G D : ℝ) (_hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (_hs : 6*t ≤ 1) (hl : 16*t ≤ (1-t)^2)
    (hG : G ≤ 2*t*p-(1-6*t)*p^2+8*q)
    (hD : t^2*p+(1-t)^2*q/4 ≤ D) :
    t*G + t*(1-6*t)*p^2 ≤ 2*D := by
  linarith only [hD,mul_le_mul_of_nonneg_right hl hq,mul_le_mul_of_nonneg_left hG ht]

theorem cubic (p q t G D : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (_ht : 0 ≤ t) (hs : 6*t ≤ 1)
    (hG : G ≤ 2*t*p-(1-6*t)*p^2+8*q)
    (hD : t^2*p+(1-t)^2*q/4 ≤ D) :
    16*(1-6*t)*(G-8*q)^3 ≤ 27*D^2 := by
  have hd : t^2*p ≤ D := by linarith [mul_nonneg (sq_nonneg (1-t)) hq]
  have a : 0 ≤ 1-6*t := by linarith
  by_cases hx : 0 ≤ G-8*q
  · have h := pow_le_pow_left₀ hx (show G-8*q ≤ 2*t*p-(1-6*t)*p^2 by linarith) 3
    have step := mul_le_mul_of_nonneg_left h (show 0 ≤ 16*(1-6*t) by positivity)
    have w : 0 ≤ p^2*(2*(1-6*t)*p-t)^2*((2*(1-6*t)*p-5*t)^2+2*t^2) := by positivity
    linarith only [step,w,pow_le_pow_left₀ (show 0 ≤ t^2*p by positivity) hd 2]
  · have h0 : (G-8*q)^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0) (by positivity)
#print axioms pole
#print axioms cubic
#print axioms upper
end Loom.Ridge
