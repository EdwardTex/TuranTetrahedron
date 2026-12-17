import Bridge
namespace Bridge
noncomputable section
open Cloth Shuttle
open scoped Classical
set_option maxHeartbeats 1000000
/-- Two rows may share the same column deficits. -/
lemma twoRows {d e b c h : ℝ} (hi : d ≤ 1)
    (bn : 0 ≤ b) (cn : 0 ≤ c) (bu : b ≤ 1)
    (left : (1-b)*d ≤ h) (both : (1-b)*(d-e)+(1-c)*e ≤ h) :
    d+e+min (d-e) (1-(d-e)) ≤ 2*h+b+c := by
  have a := min_le_left (d-e) (1-(d-e))
  have k := min_le_right (d-e) (1-(d-e))
  rcases le_total b c with q|q
  · linarith only [a,q,left,mul_nonneg bn (sub_nonneg.mpr hi)]
  · have j := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr bu)
    have t := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr q)
    have v := mul_le_mul_of_nonneg_left a cn
    linarith only [j,t,v,both,mul_nonneg cn (sub_nonneg.mpr hi)]
variable {V Y : Type} [Fintype V] [Fintype Y] (m : Mass V) (n : Mass Y)
lemma twoPayments (U W : V → Prop) (g : V → ℝ) (b c : ℝ)
    (gn : ∀ i, 0 ≤ g i) (bu : b ≤ 1)
    (h : ∀ i, U i → 1 ≤ g i+b) (k : ∀ i, W i → 1 ≤ g i+c) :
    (1-b)*m.vol U ≤ av m g ∧ (1-b)*(m.vol U-m.vol W)+(1-c)*m.vol W ≤ av m g := by
  constructor
  · rw [←mark,←left]
    apply mono; intro i
    by_cases p : U i
    · rw [z_yes p]; linarith [h i p]
    · rw [z_no p, mul_zero]; exact gn i
  rw [←mark,←mark,←minus,←left,←left,←plus]
  apply mono; intro i
  by_cases p : U i <;> by_cases q : W i
  · rw [z_yes p,z_yes q]; linarith [k i q]
  · rw [z_yes p,z_no q]; linarith [h i p]
  · rw [z_no p,z_yes q]; linarith [k i q]
  · rw [z_no p,z_no q]; linarith [gn i]
def dist (d e : ℝ) := |d-e|
def reserve (d e : ℝ) := min ((dist d e)^2) ((1-dist d e)^2)
lemma splitDist (d e : ℝ) :
    d+e+min (dist d e) (1-dist d e) =
    2*(d+e-min d e)-(d^2+e^2)+2*d*e+reserve d e := by
  unfold reserve dist
  rcases le_total d e with l|l
  · rw [abs_of_nonpos (by linarith : d-e ≤ 0),min_eq_left l]
    rcases le_total (-(d-e)) (1- -(d-e)) with h|h
    · rw [min_eq_left h,min_eq_left (by nlinarith : (-(d-e))^2 ≤ (1- -(d-e))^2)]; ring
    · rw [min_eq_right h,min_eq_right (by nlinarith : (1- -(d-e))^2 ≤ (-(d-e))^2)]; ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ d-e),min_eq_right l]
    rcases le_total (d-e) (1-(d-e)) with h|h
    · rw [min_eq_left h,min_eq_left (by nlinarith : (d-e)^2 ≤ (1-(d-e))^2)]; ring
    · rw [min_eq_right h,min_eq_right (by nlinarith : (1-(d-e))^2 ≤ (d-e)^2)]; ring
theorem weightedCover (w : ℝ) (U : Y → V → Prop) (g : V → ℝ) (b D : Y → ℝ)
    (hw : 0 < w) (gn : ∀ i, 0 ≤ g i) (bn : ∀ y, 0 ≤ b y)
    (width : ∀ y, D y = w*m.vol (U y)) (cap : ∀ y, D y ≤ 1)
    (edge : ∀ y i, U y i → 1 ≤ g i+b y) :
    2*av n D - av n (fun y => (D y)^2) + (av n D)^2 -
      av n (fun y => av n fun j => min (D y) (D j)) +
      (av n (fun y => av n fun j => reserve (D y) (D j)))/2 ≤
    w*av m g+av n b := by
  let t := fun y => min (b y) 1
  have tn : ∀ y, 0 ≤ t y := fun y => le_min (bn y) (by norm_num)
  have tu : ∀ y, t y ≤ 1 := fun _ => min_le_right _ _
  have tb : ∀ y, t y ≤ b y := fun _ => min_le_left _ _
  have tc : ∀ y i, U y i → 1 ≤ g i+t y := by
    intro y i e
    unfold t
    rw [←min_add_add_left]
    exact le_min (edge y i e) (by linarith [gn i])
  have l : ∀ y j, D y + D j + min (D y-D j) (1-(D y-D j)) ≤
      2*(w*av m g) + t y + t j := by
    intro y j
    have z := twoPayments m (U y) (U j) g (t y) (t j) gn (tu y) (tc y) (tc j)
    apply twoRows (cap y) (tn y) (tn j) (tu y)
    · rw [width]
      linarith only [mul_le_mul_of_nonneg_left z.1 hw.le]
    · rw [width,width]
      linarith only [mul_le_mul_of_nonneg_left z.2 hw.le]
  have v : ∀ y j, D y+D j+min (dist (D y) (D j)) (1-dist (D y) (D j)) ≤
      2*(w*av m g)+b y+b j := by
    intro y j
    unfold dist
    rcases le_total (D j) (D y) with c|c
    · rw [abs_of_nonneg (sub_nonneg.mpr c)]
      linarith only [l y j,tb y,tb j]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr c)]
      linarith only [l j y,tb y,tb j]
  have a := mon2 n n v
  simp only [splitDist,plus,minus,Shuttle.const,left,right] at a
  linarith only [a]
#print axioms weightedCover
def value (d e : ℝ) := d+e+min (dist d e) (1-dist d e)
lemma symmetric (d e : ℝ) : value d e = value e d := by
  unfold value dist
  rw [abs_sub_comm,add_comm d e]
/-- k,l are scaled row degrees and may exceed one. -/
lemma pairStrong {d e k l b c h : ℝ} (le : e ≤ d) (en : 0 ≤ e) (du : d ≤ 1)
    (bk : 1 ≤ k) (cl : 1 ≤ l) (bn : 0 ≤ b) (cn : 0 ≤ c)
    (x : d*(k^2-b) ≤ h) (z : 0 ≤ h)
    (y : (d-e)*(k^2-b)+e*(l^2-c) ≤ h) (z' : e*(l^2-c) ≤ h) :
    value d e + 2*d*(k-1)+2*e*(l-1) ≤ 2*h+b+c := by
  have dn := en.trans le
  have p : d+e ≤ value d e ∧ value d e ≤ 2*d ∧ value d e ≤ 1+2*e := by
    unfold value dist
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    rcases le_total (d-e) (1-(d-e)) with i|i
    · rw [min_eq_left i]; constructor <;> first | linarith | constructor <;> linarith
    · rw [min_eq_right i]; constructor <;> first | linarith | constructor <;> linarith
  let a := min 1 (value d e-e)
  let f := value d e-a
  have ac : d ≤ a := le_min du (by linarith [p.1])
  have au : a ≤ 1 := min_le_left _ _
  have fc : e ≤ f := by unfold f; linarith [show a ≤ value d e-e from min_le_right _ _]
  have fu : f ≤ 1 ∧ f ≤ 2*e := by
    unfold f a
    rcases le_total 1 (value d e-e) with h|h
    · rw [min_eq_left h]; constructor <;> linarith [p.2.1,p.2.2]
    · rw [min_eq_right h]; constructor <;> linarith
  have sum : a+f=value d e := by unfold f; ring
  have an := dn.trans ac
  have fn := en.trans fc
  have cost : a*(k^2-b)+f*(l^2-c) ≤ 2*h := by
    by_cases q : k^2-b ≤ 0
    · rcases le_total (l^2-c) 0 with j|j
      · linarith only [z,mul_nonpos_of_nonneg_of_nonpos an q,mul_nonpos_of_nonneg_of_nonpos fn j]
      · linarith only [z',mul_nonpos_of_nonneg_of_nonpos an q,mul_le_mul_of_nonneg_right fu.2 j]
    have r : 0 ≤ k^2-b := le_of_not_ge q
    have m := mul_le_mul_of_nonneg_right (show a+f ≤ 2*d by linarith [p.2.1]) r
    rcases le_total (l^2-c) (k^2-b) with s|s
    · linarith only [x,m,mul_le_mul_of_nonneg_left s fn]
    · linarith only [y,m,mul_le_mul_of_nonneg_right fu.2 (sub_nonneg.mpr s)]
  linarith only [cost,sum,mul_le_mul_of_nonneg_right au bn,mul_le_mul_of_nonneg_right fu.1 cn,
    mul_nonneg an (sq_nonneg (k-1)),mul_nonneg fn (sq_nonneg (l-1)),
    mul_nonneg (sub_nonneg.mpr ac) (sub_nonneg.mpr bk),
    mul_nonneg (sub_nonneg.mpr fc) (sub_nonneg.mpr cl)]
#print axioms pairStrong

omit [Fintype V] in
theorem rowAverage (D K b : Y → ℝ) (h : ℝ) (hn : 0 ≤ h)
    (dn : ∀ y, 0 ≤ D y) (du : ∀ y, D y ≤ 1)
    (ku : ∀ y, 1 ≤ K y) (bn : ∀ y, 0 ≤ b y)
    (u : ∀ y, D y * (K y ^ 2 - b y) ≤ h)
    (v : ∀ y j, D j ≤ D y →
      (D y-D j)*(K y ^ 2-b y)+D j*(K j ^ 2-b j) ≤ h) :
    2*av n (fun y => D y*K y) - av n (fun y => (D y)^2) + (av n D)^2 -
      av n (fun y => av n fun j => min (D y) (D j)) +
      (av n (fun y => av n fun j => reserve (D y) (D j)))/2 ≤ h+av n b := by
  have l : ∀ y j, D j ≤ D y → value (D y) (D j)+2*D y*(K y-1)+2*D j*(K j-1)
      ≤ 2*h+b y+b j :=
    fun y j p => pairStrong p (dn j) (du y) (ku y) (ku j) (bn y) (bn j)
      (u y) hn (v y j p) (u j)
  have q : ∀ y j, value (D y) (D j)+2*(D y*K y)-2*D y+2*(D j*K j)-2*D j
      ≤ 2*h+b y+b j := by
    intro y j
    rcases le_total (D j) (D y) with e|e
    · linarith only [l y j e]
    · rw [symmetric]
      linarith only [l j y e]
  have a := mon2 n n q
  simp only [value,splitDist,plus,minus,Shuttle.const,left,right] at a
  linarith only [a]
theorem saturated (w : ℝ) (U : Y → V → Prop) (g : V → ℝ) (b D K : Y → ℝ)
    (hw : 0 < w) (gn : ∀ i, 0 ≤ g i) (bn : ∀ y, 0 ≤ b y)
    (width : ∀ y, D y = w*m.vol (U y)) (cap : ∀ y, D y ≤ 1)
    (large : ∀ y, 1 ≤ K y)
    (edge : ∀ y i, U y i → K y ^ 2 ≤ g i+b y) :
    2*av n (fun y => D y*K y) - av n (fun y => (D y)^2) + (av n D)^2 -
      av n (fun y => av n fun j => min (D y) (D j)) +
      (av n (fun y => av n fun j => reserve (D y) (D j)))/2 ≤ w*av m g+av n b := by
  have hn := mul_nonneg hw.le (pos m gn)
  have dn : ∀ y, 0 ≤ D y := by intro y; rw [width]; exact mul_nonneg hw.le (m.nn _)
  have u : ∀ y, D y * (K y ^ 2 - b y) ≤ w*av m g := by
    intro y
    have v : m.vol (U y)*(K y^2-b y) ≤ av m g := by
      rw [←mark,←right]
      apply mono; intro i
      by_cases c : U y i
      · rw [z_yes c]; linarith [edge y i c]
      · rw [z_no c,zero_mul]; exact gn i
    rw [width,mul_assoc]
    exact mul_le_mul_of_nonneg_left v hw.le
  apply rowAverage n D K b _ hn dn cap large bn u
  intro y j l
  by_cases p : K y^2-b y ≤ 0
  · linarith only [u j,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) p]
  have z' : (m.vol (U y)-m.vol (U j))*(K y^2-b y)+m.vol (U j)*(K j^2-b j) ≤ av m g := by
    rw [←mark,←mark,←minus,←right,←right,←plus]
    apply mono; intro i
    by_cases a : U y i <;> by_cases c : U j i
    · rw [z_yes a,z_yes c]; linarith [edge j i c]
    · rw [z_yes a,z_no c]; linarith [edge y i a]
    · rw [z_no a,z_yes c]; linarith [edge j i c]
    · rw [z_no a,z_no c]; linarith [gn i]
  rw [width,width]
  linarith only [mul_le_mul_of_nonneg_left z' hw.le]
#print axioms saturated
/-- In units where a full reference width has mass 1. -/
lemma integrateStrong (w : ℝ) (a : ℝ) (t : V → ℝ)
    (hw : 0 < w) (nn : ∀ i, 0 ≤ t i) (up : ∀ i, t i ≤ a)
    (mass : w*av m t = a) : w*av m (fun i => (t i)^2) ≤ a^2 := by
  have e := mono m fun i => mul_le_mul_of_nonneg_right (up i) (nn i)
  rw [left] at e
  simp only [pow_two]
  linarith only [mul_le_mul_of_nonneg_left e hw.le,congrArg (fun b => b*a) mass]

lemma bridgeStrong {w a K D G B T R L : ℝ} (hw : 0 < w)
    (fee : w^2*(2*K-D)+a^2-w*T+R ≤ w^3*G+w^2*B)
    (load : w*L ≤ a^2) :
    w*(2*K-D)-w^2*G-w*B-T+L ≤ -R/w := by
  rw [le_div_iff₀ hw]
  linarith only [fee,load]
#print axioms integrateStrong
#print axioms bridgeStrong
