import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace SplitPay
noncomputable section
set_option maxHeartbeats 2000000

lemma mix {a b c d r : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (_hd : 0 ≤ d) (hr : 0 ≤ r) (h1 : r ≤ a) (h2 : r ≤ d+b) :
    (c+r)^2 ≤ c^2+2*c*(a+b)+2*a*b+d^2 := by
  linarith only [mul_nonneg hc (show 0 ≤ a+b-r by linarith),
    mul_nonneg (sub_nonneg.mpr h1) hb, mul_nonneg hr (sub_nonneg.mpr h2),
    sq_nonneg (r-d)]

lemma contact {a b c P v w L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : c^2+2*c*(a+b)+2*a*b ≤ P)
    (h1 : L ≤ v+b+c) (h2 : L ≤ w+a+c) :
    (max (L-min v w) 0)^2 ≤ P+(v-w)^2 := by
  rcases le_total w v with e|e
  · rw [min_eq_right e]
    let r := min a (v-w+b)
    have hr : 0 ≤ r := le_min ha (by linarith)
    have h := mix ha hb hc (sub_nonneg.mpr e) hr (min_le_left _ _) (min_le_right _ _)
    have g : max (L-w) 0 ≤ c+r := by
      apply max_le _ (add_nonneg hc hr)
      suffices L-w-c ≤ r by linarith
      exact le_min (by linarith) (by linarith)
    exact (pow_le_pow_left₀ (le_max_right _ _) g 2).trans (by linarith only [h,hp])
  rw [min_eq_left e]
  let r := min b (w-v+a)
  have hr : 0 ≤ r := le_min hb (by linarith)
  have h := mix hb ha hc (sub_nonneg.mpr e) hr (min_le_left _ _) (min_le_right _ _)
  have g : max (L-v) 0 ≤ c+r := by
    apply max_le _ (add_nonneg hc hr)
    suffices L-v-c ≤ r by linarith
    exact le_min (by linarith) (by linarith)
  exact (pow_le_pow_left₀ (le_max_right _ _) g 2).trans (by linarith only [h,hp])

lemma harmonic {s t v w : ℝ} (ht : 0 < t) (hs : t ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    2*min v w+(v-w)^2/s ≤ s*t/(s+t)+v^2/s+w^2/t := by
  have sp := ht.trans_le hs
  let m := min v w
  have mn : 0 ≤ m := le_min hv hw
  have mm : m*m ≤ v*w := mul_le_mul (min_le_left _ _) (min_le_right _ _) mn hv
  have mw : m^2 ≤ w^2 := pow_le_pow_left₀ mn (min_le_right _ _) 2
  change 2*m+(v-w)^2/s ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < s*t*(s+t) by positivity)
  have e (x : ℝ) : s*t*(s+t)*(x/s) = t*(s+t)*x := by
    rw [mul_assoc s, mul_comm s, mul_assoc,mul_div_cancel₀ _ sp.ne']
  have f (x : ℝ) : s*t*(s+t)*(x/t) = s*(s+t)*x := by
    rw [mul_right_comm s, mul_assoc, mul_div_cancel₀ _ ht.ne']
  have g (x : ℝ) : s*t*(s+t)*(x/(s+t)) = s*t*x := by
    rw [mul_assoc (s*t),mul_div_cancel₀ _ (add_pos sp ht).ne']
  rw [mul_add, e, mul_add _ (_+_),f,mul_add _ (_/_),g,e]
  linarith only [sq_nonneg (s*t-(s+t)*m),
    mul_nonneg (mul_nonneg ht.le (add_nonneg sp.le ht.le)) (sub_nonneg.mpr mm),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (add_nonneg sp.le ht.le)) (sub_nonneg.mpr mw)]

theorem localCharge {a b c s t v w P Q L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (hs : t ≤ s) (hv : 0 ≤ v) (hw : 0 ≤ w) (hq : 0 ≤ Q)
    (hp : c^2+2*c*(a+b)+2*a*b ≤ P+Q)
    (h1 : L ≤ v+b+c) (h2 : L ≤ w+a+c) :
    2*L ≤ s+s*t/(s+t)+(P+v^2)/s+(Q+w^2)/t := by
  have sp := ht.trans_le hs
  have e := contact ha hb hc hp h1 h2
  have f : 2*(L-min v w) ≤ s+(P+Q+(v-w)^2)/s := by
    rw [← sub_le_iff_le_add', le_div_iff₀ sp]
    linarith only [e,sq_nonneg (s-max (L-min v w) 0),
      mul_le_mul_of_nonneg_left (le_max_left (L-min v w) 0) sp.le]
  rw [add_div,add_div] at f
  rw [add_div P,add_div Q]
  linarith only [f,harmonic ht hs hv hw,div_le_div_of_nonneg_left hq ht hs]

#print axioms mix
#print axioms contact
#print axioms harmonic
#print axioms localCharge
end
end SplitPay

namespace SplitPay
noncomputable section
open Finset
set_option maxHeartbeats 1800000

lemma cauchy {E : Type} [Fintype E] (p s a : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, 0 < s i) :
    (∑ i, p i*a i)^2 ≤ (∑ i, p i*s i)*(∑ i, p i*a i^2/s i) := by
  let A := ∑ i,p i*a i
  let L := ∑ i,p i*s i
  have g : 2*A*L*(∑ i,p i*a i)-A^2*(∑ i,p i*s i) ≤ L^2*(∑ i,p i*a i^2/s i) := by
    rw [mul_sum _ _ (2*A*L),mul_sum _ _ (A^2),mul_sum _ _ (L^2),←sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_div_assoc,le_div_iff₀ (hs i)]
    linarith only [mul_nonneg (hp i) (sq_nonneg (A*s i-L*a i))]
  have h : 0 ≤ L := sum_nonneg fun i _ => mul_nonneg (hp i) (hs i).le
  change 2*A*L*A-A^2*L ≤ _ at g
  change A^2 ≤ L*_
  rcases h.eq_or_lt with e|e
  · have z : ∀ i, p i = 0 := by
      intro i
      have m : p i*s i ≤ L := single_le_sum (f:=fun j => p j*s j)
        (fun j _ => mul_nonneg (hp j) (hs j).le) (mem_univ i)
      exact le_antisymm (le_of_mul_le_mul_right (by simpa only [zero_mul] using m.trans_eq e.symm) (hs i)) (hp i)
    simp [A,z]
  apply le_of_mul_le_mul_left _ e
  linarith only [g]

lemma triangle {T L Y A U B : ℝ} (hl : 0 ≤ L) (hy : 0 ≤ Y) (hu : 0 ≤ U)
    (hc : A^2 ≤ L*B) (h : B ≤ 2*(T-A+U/3))
    (cond : 2*L*T ≤ 2*L*Y+Y^2) (zero : L = 0 → A = 0) :
    A ≤ Y+U := by
  rcases hl.eq_or_lt with e|e
  · rw [zero e.symm];linarith
  by_contra! he
  have f : Y < A := by linarith
  linarith only [hc,mul_le_mul_of_nonneg_left h hl,cond,
    mul_pos (sub_pos.mpr f) (show 0 < A+Y by linarith),
    mul_nonneg hl hu,mul_pos e (sub_pos.mpr he)]

lemma adjacent {T L Y M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (ht : T ≤ M) (hr : 49*L ≤ 50*M) (hy : 49*M ≤ 66*Y) :
    2*L*T ≤ 2*L*Y+Y^2 := by
  have k : 0 ≤ Y := by linarith
  linarith only [mul_le_mul_of_nonneg_left ht hl,
    mul_le_mul_of_nonneg_left hy hl, mul_le_mul_of_nonneg_left hr k,
    mul_le_mul_of_nonneg_left hy k, sq_nonneg Y]

lemma bookkeeping {h d L Q A U V : ℝ}
    (c : V = L/2+Q/2) (mono : h = d-V+(A-U)/3)
    (tri : A ≤ 3*Q/2+U) : h+L/2 ≤ d := by linarith
end
end SplitPay

namespace SplitPay
noncomputable section
open Finset
set_option maxHeartbeats 2000000

-- A finite row sum bound, with degrees allowed to vanish.
variable {V : Type} [Fintype V]
def cost (p : V → V → ℝ) (u : V → V → ℝ) := ∑ i, ∑ j, p i j*u i j
def load (w b : V → ℝ) := ∑ i,w i*b i

lemma row (p : V → V → ℝ) (w t b : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (mass : ∀ i, ∑ j,p i j = w i*t i) :
    cost p (fun i _ => b i/t i) ≤ load w b := by
  apply sum_le_sum
  intro i _
  rw [←sum_mul,mass i,mul_assoc]
  by_cases ht : t i = 0
  · simp only [ht,div_zero,mul_zero]
    exact mul_nonneg (hw i) (hb i)
  rw [mul_div_cancel₀ _ ht]

lemma accumulate (p m u R : V → V → ℝ) (w t b : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i j, 0 ≤ p i j) (sym : ∀ i j, p i j = p j i)
    (mass : ∀ i, ∑ j,p i j = w i*t i)
    (ch : ∀ i j, 0 < p i j → 2*(1-u i j+m i j) ≤ R i j+b i/t i+b j/t j)
    {h : ℝ} (mono : h+cost p R/2 ≤ cost p (fun _ _ => 1)) :
    h+cost p m ≤ cost p u + load w b := by
  have a := row p w t b hw hb mass
  have c : cost p (fun _ j => b j/t j) = cost p (fun i _ => b i/t i) := by
    unfold cost
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym i j]
  have g : 2*(cost p (fun _ _ => 1)-cost p u+cost p m) ≤ cost p R+
      cost p (fun i _ => b i/t i)+cost p (fun _ j => b j/t j) := by
    unfold cost
    rw [←sum_sub_distrib,←sum_add_distrib,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←sum_sub_distrib,←sum_add_distrib,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    rcases (hp i j).eq_or_lt with z|z
    · simp [← z]
    linarith only [mul_le_mul_of_nonneg_left (ch i j z) z.le]
  linarith only [a,c,g,mono]

-- A and B are the two kinds of split points, C points to both.
-- For every counted ordered pair in the support one of the two faces is missing.
def charge (a b c : V → ℝ) (i j : V) :=
  c i*c j+c i*(a j+b j)+(a i+b i)*c j+a i*b j+b i*a j

lemma requests (w a b c : V → ℝ) (P Q : V → V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ch : ∀ i j, charge a b c i j ≤ P i j + Q i j) :
    (load w c)^2 + 2*load w c*(load w a+load w b)+2*load w a*load w b ≤
      cost (fun i j => w i*w j) P + cost (fun i j => w i*w j) Q := by
  let p := fun i j => w i*w j
  have pair (x y : V → ℝ) : cost p (fun i j => x i*y j) = load w x*load w y := by
    unfold cost load p
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have add (X Y : V → V → ℝ) : cost p (fun i j => X i j+Y i j) = cost p X+cost p Y := by
    simp only [cost,mul_add,sum_add_distrib]
  have paid : cost p (charge a b c) ≤ cost p (fun i j => P i j+Q i j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ch i j) (mul_nonneg (hw i) (hw j))
  have e : charge a b c = fun i j => c i*c j+
      c i*a j+c i*b j+a i*c j+b i*c j+a i*b j+b i*a j := by
    funext i j
    unfold charge
    ring
  rw [e] at paid
  simp only [add,pair] at paid
  change _ ≤ cost p P + cost p Q
  linarith only [paid]

#print axioms cauchy
#print axioms triangle
#print axioms adjacent
#print axioms bookkeeping
#print axioms row
#print axioms accumulate
#print axioms requests
end
end SplitPay

namespace SplitPay
noncomputable section
set_option maxHeartbeats 1600000
lemma imbalance {a b c s v w P Q Z L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s)
    (hp : c^2+2*c*(a+b)+2*a*b ≤ P+Q+Z)
    (h1 : L ≤ v+b+c) (h2 : L ≤ w+a+c) :
    2*L ≤ s+2*min v w+(Z+(v-w)^2)/s+P/s+Q/s := by
  have e := contact ha hb hc hp h1 h2
  have f : 2*(L-min v w) ≤ s+(P+Q+Z+(v-w)^2)/s := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hs]
    linarith only [e,sq_nonneg (s-max (L-min v w) 0),
      mul_le_mul_of_nonneg_left (le_max_left (L-min v w) 0) hs.le]
  simp only [add_div] at f ⊢
  linarith only [f]

theorem score {h d V A U S M R L P O E B Y : ℝ}
    (mono : h=d-V+(A-U)/3) (sum : 2*V=S+M)
    (bound : 2*L ≤ S+R+2*P+2*O)
    (table : Y ≤ E+h+L-d-P-O)
    (defect : B=R-M) :
    Y ≤ E+(A-U)/3+B/2 := by linarith only [mono,sum,bound,table,defect]

lemma regularOverlap {a b c v w P Q Z L s t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s)
    (hp : c^2+2*c*(a+b)+2*a*b ≤ P+Q+Z)
    (h1 : L ≤ v+b+c) (h2 : L ≤ w+a+c) (hv : v = 0) (hw : w = 0)
    (hz : Z ≤ s*t) : 2*L ≤ s+t+P/s+Q/s := by
  have g := imbalance ha hb hc hs hp h1 h2
  rw [hv,hw] at g
  simp only [min_self,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at g
  linarith only [g,(div_le_iff₀ hs).mpr (show Z ≤ t*s by linarith)]

-- The four points are X,Y,Z,W. X and Y have the same colour.
-- The table codes all nondecreasing triples.
def tr (x y z : Fin 4) : Bool :=
  let i := min x.val (min y.val z.val)
  let k := max x.val (max y.val z.val)
  let j := x.val+y.val+z.val-i-k
  [1,12,112,22,223,33,133,123].contains (100*i+10*j+k)
set_option maxRecDepth 8000
theorem four : ∀ i j k l : Fin 4, (tr i j k && tr i j l && tr i k l && tr j k l) = false := by decide +kernel
theorem tableSym : ∀ i j k : Fin 4, tr i j k = tr j k i ∧ tr i j k = tr j i k := by decide +kernel
#print axioms four
#print axioms tableSym
#print axioms imbalance
#print axioms score
#print axioms regularOverlap
end
end SplitPay
