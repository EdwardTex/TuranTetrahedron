import Base
namespace Lace
/-- All lengths are divided by the reference size t. E and w are quadratic,
H measures the unused part of the cubic budget. V is the centred square integral. -/
theorem coercive {d p q w H V E b : ℝ}
    (b0 : 0 ≤ b) (bs : b ≤ 1/10) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hw : 0 ≤ w) (hu : 0 ≤ H) (_hv : 0 ≤ V)
    (eg : E ≤ 2*q - p - d^2 - w) (price : 3-b ≤ E)
    (cost : V + 4*q - 4*d - d*p + H ≤ 4+b)
    (cs : (q-2*d)^2 ≤ d*V) :
    d ≤ 3/2 ∧ V + H + 2*w + 2*(d-1)^2 + p/2 ≤ 3*b := by
  have cap : d*(3-b) ≤ 4+b := by
    rcases hd.eq_or_lt with z|z
    · rw [←z]; linarith
    apply le_of_mul_le_mul_left _ z
    linarith only [mul_le_mul_of_nonneg_left cost hd,cs,sq_nonneg (q-d^2),
      mul_nonneg hd hu,mul_nonneg (sq_nonneg d) hw,mul_le_mul_of_nonneg_left (price.trans eg) (sq_nonneg d)]
  have h : d ≤ 3/2 := by nlinarith
  exact ⟨h, by linarith only [price,eg,cost,mul_le_mul_of_nonneg_right h hp]⟩

/-- Missing mass per column outside the high-degree set is charged to V.
The missing mass not used on the chosen columns pays for all competing columns. -/
theorem commonColumns {D F O bad a p k V b g : ℝ}
    (hb : 0 ≤ b) (hg : 0 < g) (gu : g ≤ 1/4)
    (bp : p ≤ 1/4) (hk : 2-g ≤ k)
    (hF : k^2-p ≤ F)
    (tail : g^2*bad ≤ V) (defect : V ≤ 3*b)
    (area : D ≤ bad+O) (out : O ≤ a) (un : a ≤ 3*b) :
    1 < F ∧ g^2*D ≤ 4*b := by
  have sq : g^2 ≤ 1/3 := by nlinarith
  constructor
  · nlinarith
  · linarith only [tail,defect,mul_le_mul_of_nonneg_left (by linarith : D ≤ bad+3*b)
      (sq_nonneg g),mul_le_mul_of_nonneg_right sq hb]

/-- v is the exceptional B mass. On regular columns with 1 ≤ k ≤ 3,
the loss from missing edges B- to C is at most three times their area. -/
theorem exception {d v u miss lost hole H w b : ℝ}
    (h : 3/4 ≤ d) (hv : 0 ≤ v) (hm : miss ≤ 1/4)
    (dh : d ≤ 3/2) (hl : lost ≤ 2*b) (hh : hole ≤ 2*b) (hh0 : 0 ≤ hole)
    (cover : (d-miss)*v - 3*lost - d*hole ≤ H)
    (uh : H ≤ 3*b) (ww : (u-v)^2 ≤ w) (wb : w ≤ 2*b) :
    v ≤ 24*b ∧ (u-v)^2 ≤ 2*b := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ d-miss by linarith) hv,
      mul_le_mul_of_nonneg_right dh hh0,hh,hl,uh,cover]
  · exact ww.trans wb

/-- Rigidity of the three separate budgets. Here b is the cube root of
the relative budget of a single direction. -/
theorem jensen (b : ℝ) (h : 0 ≤ b) :
    (b-1)^2 ≤ 2*b^3+1-3*b^2 := by
  linarith only [mul_nonneg h (sq_nonneg (b-1))]
#print axioms coercive
#print axioms exception
