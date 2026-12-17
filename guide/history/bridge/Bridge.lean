import Kernel
namespace Bridge
noncomputable section
open Cloth Shuttle
open scoped Classical
set_option maxHeartbeats 1500000
/-- Exact signs with the single-direction index i and its predecessor. -/
structure Data where
  T : ℝ
  S : ℝ
  J : ℝ
  N : ℝ
  G : ℝ
  V : ℝ
  E : ℝ
  R : ℝ
  B : ℝ
  D : ℝ
  K : ℝ
  F : ℝ
  P : ℝ
  dot : ℝ
  miss : ℝ
  hole : ℝ
  outside : ℝ
  leak : ℝ
  err : ℝ
  saving : ℝ
namespace Data
variable (w : ℝ) (a b c : Data)
def inc := -w^2*a.G+w*a.E+a.R-a.V/w
def gap := a.J+a.N-a.T+a.leak+a.err+w*a.outside-2*(w-1)*(a.miss+a.hole)-a.saving
def penalty := a.N+b.S-2*a.dot
structure Ledger (w : ℝ) (a b : Data) : Prop where
  front : a.E ≤ 2*a.K-a.D-a.B-2*a.miss-2*a.hole+a.outside
  reverse : b.R ≤ -b.S-b.T-b.P+2*a.F+2*b.miss+2*a.hole+b.err
  joint : w*(2*a.K-a.D)+2*a.F ≤ w^2*a.G+w*a.B+a.J+2*a.dot+
          b.P+b.V/w+a.leak-a.saving
lemma one (hw : 0 < w) (h : Ledger w a b) :
    -w^2*a.G+w*a.E+b.R-b.V/w ≤ gap w a - penalty a b +
      (a.T+2*b.miss+b.err)-(b.T+2*a.miss+a.err) := by
  unfold gap penalty
  linarith only [mul_le_mul_of_nonneg_left h.front hw.le,h.reverse,h.joint]
theorem three (hw : 0 < w) (h : Ledger w a c) (i : Ledger w b a) (j : Ledger w c b) :
    inc w a+inc w b+inc w c ≤ gap w a+gap w b+gap w c-
      (penalty a c+penalty b a+penalty c b) := by
  unfold inc
  linarith only [one w a c hw h,one w b a hw i,one w c b hw j]
theorem total {x z dx dy P : ℝ} (hx : 0 < x) (hz : 0 < z) (e : w=x/z)
    (h : Ledger w a c) (i : Ledger w b a) (j : Ledger w c b)
    (count : 9*(P-5/9) = x*z^2*(inc w a+inc w b+inc w c)-x^3*dx-z^3*dy) :
    9*(P-5/9) ≤ x*z^2*(gap w a+gap w b+gap w c-
      (penalty a c+penalty b a+penalty c b))-x^3*dx-z^3*dy := by
  rw [count]
  have hw : 0 < w := e.symm ▸ div_pos hx hz
  linarith only [mul_le_mul_of_nonneg_left (three w a b c hw h i j)
    (show 0 ≤ x*z^2 by positivity)]
end Data
variable {V Y : Type} [Fintype V] [Fintype Y] (m : Mass V) (n : Mass Y)
lemma mismatch (U : Y → V → Prop) (t : Y → V → ℝ) :
    norm m n t + av m (fun i => (s n U i)^2) -
      2*av m (fun i => (av n fun y => t y i)*s n U i) =
    av m (fun i => ((av n fun y => t y i)-s n U i)^2) := by
  unfold norm
  rw [←plus,←left,←minus]
  apply Shuttle.cong; intro i; ring
lemma rowRange (U : Y → V → Prop) (w : ℝ) (hw : 0 < w) (y : Y) (i : V)
    (h : 0 < s n U i) (b : 0 < d m U y) :
    d m U y / max (d m U y) (s n U i/w) = r w (d m U y) (s n U i) := by
  unfold r
  rcases le_total (s n U i/w) (d m U y) with e|e
  · have p := (div_le_iff₀ hw).mp e
    rw [max_eq_left e,div_self b.ne',min_eq_left ((le_div_iff₀ h).mpr (by linarith))]
  · have p := (le_div_iff₀ hw).mp e
    rw [max_eq_right e,min_eq_right ((div_le_iff₀ h).mpr (by linarith))]
    field_simp
    ring
lemma pay (f : Y → V → ℝ) (p : V → ℝ)
    (hn : ∀ i, 0 ≤ p i) (cap : ∀ i, av n (fun y => f y i) ≤ 1) :
    av n (fun y => av m (fun i => f y i*p i)) ≤ av m p := by
  rw [flip n m]
  apply mono; intro i
  rw [right]
  exact mul_le_of_le_one_left (hn i) (cap i)
#print axioms Data.total
#print axioms mismatch
/-- Capping a density row and comparing it to the smaller of two widths. -/
lemma rowDot (w : ℝ) (U : Y → V → Prop) (t : Y → V → ℝ)
    (nn : ∀ y i, 0 ≤ t y i) (up : ∀ y i, t y i ≤ 1)
    (masses : ∀ y, av m (t y) ≤ d m U y)
    (cap : ∀ y i, t y i*d m U y ≤ top m n w U y)
    (strict : ∀ y b, d m U y < d m U b → av m (t y) ≤ top m n w U y)
    (y b : Y) (h : d m U y ≤ d m U b) :
    dot m t y b ≤ top m n w U y := by
  rcases h.eq_or_lt with e|e
  · exact equalWidth m n w U t nn cap masses y b e
  exact (mono m (fun i => mul_le_of_le_one_right (nn y i) (up b i))).trans (strict y b e)
theorem certificate (w : ℝ) (hw : 0 < w) (U : Y → V → Prop) (t : Y → V → ℝ)
    (nn : ∀ y i, 0 ≤ t y i) (up : ∀ y i, t y i ≤ 1)
    (masses : ∀ y, av m (t y) ≤ d m U y)
    (cap : ∀ y i, t y i*d m U y ≤ top m n w U y)
    (strict : ∀ y b, d m U y < d m U b → av m (t y) ≤ top m n w U y) :
    norm m n t + excess m n w U ≤ layer m n U :=
  transport m n w U t hw.le (rowDot m n w U t nn up masses cap strict)
#print axioms certificate
