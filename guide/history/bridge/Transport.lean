import Avg
namespace Bridge
noncomputable section
open Cloth Shuttle
open scoped Classical
set_option maxHeartbeats 1000000
variable {V Y : Type} [Fintype V] [Fintype Y]
def r (w d s : ℝ) := min 1 (w*d/s)
lemma rmono {w d e s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (h : d ≤ e) :
    r w d s ≤ r w e s :=
  min_le_min_left _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) hs)
lemma rlim (w d s : ℝ) : r w d s ≤ 1 := min_le_left _ _
lemma rebate {w d s : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    (1-r w d s)*s = max 0 (s-w*d) := by
  rcases hs.eq_or_lt with b|b
  · subst s
    rw [mul_zero,max_eq_left (by linarith [mul_nonneg hw hd])]
  unfold r
  rcases le_total s (w*d) with e|e
  · rw [min_eq_left ((le_div_iff₀ b).mpr (by linarith)),max_eq_left (by linarith)]
    ring
  · rw [min_eq_right ((div_le_iff₀ b).mpr (by linarith)),max_eq_right (by linarith)]
    field_simp
variable (m : Mass V) (n : Mass Y) (w : ℝ) (U : Y → V → Prop) (t : Y → V → ℝ)
def s (i : V) := av n (fun y => z (U y i))
def d (y : Y) := m.vol (U y)
def top (y : Y) := av m (fun i => z (U y i) * r w (d m U y) (s n U i))
def common (y b : Y) :=
  av m fun i => z (U y i)*z (U b i)*(1-r w (d m U y) (s n U i))
def dot (y b : Y) := av m fun i => t y i*t b i
def layer := av n fun y => av n fun b => min (d m U y) (d m U b)
def excess := av n fun y => av m fun i => z (U y i)*max 0 (s n U i-w*d m U y)
def norm := av m fun i => (av n fun y => t y i)^2
omit [Fintype V] in
lemma sn (i : V) : 0 ≤ s n U i := pos _ fun _ => zn _
omit [Fintype Y] in
lemma dotSwap (y b : Y) : dot m t y b = dot m t b y := by
  apply Shuttle.cong; intro i; exact mul_comm _ _
lemma cover (hw : 0 ≤ w) (y b : Y) (le : d m U y ≤ d m U b) :
    common m n w U y b + common m n w U b y + 2*top m n w U y ≤ 2*d m U y := by
  unfold common top d
  rw [←mark,←left,←left,←plus,←plus]
  apply mono; intro i
  have h := rmono hw (sn n U i) le
  have k := rlim w (m.vol (U y)) (s n U i)
  unfold d at h
  by_cases a : U y i <;> by_cases c : U b i <;>
    simp only [mark] <;> simp only [z, a, c, if_true, if_false,zero_mul,one_mul,mul_one,mul_zero] <;> linarith
lemma commonAvg (hw : 0 ≤ w) :
    av n (fun y => av n (common m n w U y)) = excess m n w U := by
  apply Shuttle.cong
  intro y
  unfold common
  rw [flip n m]
  apply Shuttle.cong; intro i
  rw [right,left]
  change z (U y i)*s n U i*_ = _
  rw [←rebate hw (show 0 ≤ d m U y from m.nn _) (sn n U i)]
  unfold d
  ring
theorem transport (hw : 0 ≤ w)
    (bound : ∀ y b, d m U y ≤ d m U b → dot m t y b ≤ top m n w U y) :
    norm m n t + excess m n w U ≤ layer m n U := by
  have a : ∀ y b, 2*dot m t y b + common m n w U y b + common m n w U b y ≤
      2*min (d m U y) (d m U b) := by
    intro y b
    rcases le_total (d m U y) (d m U b) with h|h
    · rw [min_eq_left h]
      linarith only [bound y b h,cover m n w U hw y b h]
    · rw [min_eq_right h,dotSwap]
      linarith only [bound b y h,cover m n w U hw b y h]
  have e := mon2 n n a
  simp only [plus,left] at e
  have eq : av n (fun y => av n fun b => common m n w U b y) = excess m n w U :=
    (flip n n _).trans (commonAvg m n w U hw)
  have f : av n (fun y => av n fun b => dot m t y b) = norm m n t := convSq m n t
  unfold layer
  linarith only [e,eq,f,commonAvg m n w U hw]
lemma narrow (tn : ∀ y i, 0 ≤ t y i) (tu : ∀ y i, t y i ≤ 1)
    (cap : ∀ y, av m (t y) ≤ top m n w U y) (y b : Y) :
    dot m t y b ≤ top m n w U y := by
  exact (mono m (fun i => mul_le_of_le_one_right (tn y i) (tu b i))).trans (cap y)
lemma equalWidth (tn : ∀ y i, 0 ≤ t y i) (tu : ∀ y i, t y i*d m U y ≤ top m n w U y)
    (cap : ∀ y, av m (t y) ≤ d m U y) (y b : Y) (h : d m U y = d m U b) :
    dot m t y b ≤ top m n w U y := by
  rcases (m.nn (U y)).eq_or_lt with e|e
  · have k : 0 ≤ top m n w U y := by
      unfold top d
      rw [←e]
      simp [r,av]
    have a : ∀ i, t y i = 0 := by
      intro i
      have u := Finset.single_le_sum (f:=fun j => m.w j * t y j)
        (fun j _ => mul_nonneg (m.pos j).le (tn y j)) (Finset.mem_univ i)
      have b' := cap y
      unfold av d at b'
      by_contra! ne
      have c := mul_pos (m.pos i) (lt_of_le_of_ne (tn y i) (Ne.symm ne))
      simp only at u
      linarith only [u,b',c,e]
    simpa only [dot,a,zero_mul,Shuttle.const] using k
  · have g : 0 < d m U y := e
    apply le_of_mul_le_mul_right _ g
    have v := mono m (fun i => mul_le_mul_of_nonneg_right (tu y i) (tn b i))
    simp only [mul_right_comm (t y _) (d m U y),right,left] at v
    unfold dot
    have j := mul_le_mul_of_nonneg_left ((cap b).trans_eq h.symm)
      (show 0 ≤ top m n w U y from (mul_nonneg (pos m (tn y)) g.le).trans (by rw [←right]; exact bound m (tu y)))
    linarith only [v,j]
#print axioms transport
