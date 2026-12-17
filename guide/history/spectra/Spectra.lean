import Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Spectra

noncomputable def loss (p s c : ℝ) := c-2/9*s-10/9*p+127/243
noncomputable def endpoint (p s c r : ℝ) := c-2/9*s-23/243-r*(p-5/9)

theorem mix {p s c d : ℝ}
    (l : d/5400 ≤ endpoint p s c (13/12))
    (r : d/5400 ≤ endpoint p s c (9/8)) :
    d/5400 + |p-5/9|/72 ≤ loss p s c := by
  unfold endpoint at *
  unfold loss
  rcases le_total p (5/9) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

-- d counts six-point failures, b the probability of two faces on four points.
theorem edits {p e b d : ℝ} (en : 0 ≤ e) (eu : e ≤ 1)
    (disjoint : p^2 ≤ 3*b+d) (reconstruction : b*e ≤ 4*d)
    (dn : 0 ≤ d) : p^2*e ≤ 13*d := by
  linarith only [mul_le_mul_of_nonneg_right disjoint en,
    reconstruction,mul_le_mul_of_nonneg_right eu dn]

theorem testFive {p e d w : ℝ} (en : 0 ≤ e) (ep : e ≤ p)
    (ratio : p^2*e ≤ 13*d) (union : d ≤ 6*w) :
    p^2*e ≤ 78*w ∧ e^3 ≤ 78*w := by
  have h : e^2 ≤ p^2 := by nlinarith [mul_nonneg en (sub_nonneg.mpr ep)]
  constructor
  · linarith
  · linarith only [ratio,union,mul_le_mul_of_nonneg_right h en]

theorem finiteVersion {p e b d n : ℝ} (en : 0 ≤ e) (eu : e ≤ 1)
    (disjoint : p^2 ≤ 3*b+d+n) (reconstruction : b*e ≤ 4*d)
    (dn : 0 ≤ d) (nn : 0 ≤ n) : p^2*e ≤ 13*d+n := by
  linarith only [mul_le_mul_of_nonneg_right disjoint en,
    reconstruction,mul_le_mul_of_nonneg_right eu (add_nonneg dn nn)]

noncomputable def density (a b c : ℝ) := 6*a*b*c+3*(a^2*b+b^2*c+c^2*a)
noncomputable def imbalance (a b c : ℝ) := a^2+b^2+c^2-(a+b+c)^2/3

theorem shape (c x y : ℝ) :
    5/9*(x+y+3*c)^3-density (x+c) (y+c) c
      - (x+y+3*c)/3*imbalance (x+c) (y+c) c =
    2*c/3*((x-y)^2+x^2+y^2)+(x*((x-2*y)^2+y^2)+y^3)/3 := by
  unfold density imbalance
  ring

theorem balance {c x y : ℝ} (cn : 0 ≤ c) (xn : 0 ≤ x)
    (yn : 0 ≤ y) (w : x+y+3*c=1) :
    imbalance (x+c) (y+c) c ≤ 3*(5/9-density (x+c) (y+c) c) := by
  have h := shape c x y
  rw [w] at h
  have pos : 0 ≤ 2*c/3*((x-y)^2+x^2+y^2)+(x*((x-2*y)^2+y^2)+y^3)/3 := by positivity
  linarith only [h,pos]

theorem editCost {p e L d : ℝ} (dn : 0 ≤ d) (en : 0 ≤ e) (eu : e ≤ 1)
    (gap : d/5400+|p-5/9|/72 ≤ L) (ratio : p^2*e ≤ 13*d) :
    e ≤ 280800*L := by
  rcases le_total p (1/2) with h|h
  · linarith only [h,gap,dn,eu,neg_le_abs (p-5/9)]
  · have a : (1/2:ℝ)^2 ≤ p^2 := by nlinarith
    linarith only [gap,abs_nonneg (p-5/9),ratio,mul_le_mul_of_nonneg_right a en]

theorem totalCost {p e L d q t : ℝ} (dn : 0 ≤ d) (cost : e ≤ 280800*L)
    (gap : d/5400+|p-5/9|/72 ≤ L) (ed : p-t ≤ e)
    (bal : q ≤ 3*(5/9-t)) : e+q ≤ 1123416*L := by
  linarith only [dn,cost,gap,ed,bal,neg_le_abs (p-5/9)]

theorem reverseCost {e q L w : ℝ} (en : 0 ≤ e)
    (l1 : w ≤ 3*q)
    (err : L ≤ (3+2/9*2+10/9)*e+(15+2/9*6+10/9*3)*w) :
    L ≤ 59*(e+q) := by linarith

theorem centered (p V Z : ℝ) :
    loss p (p^2+V) (p^3-Z) =
    2/243-Z-2/9*V-(p-5/9)*(35/81-13/9*(p-5/9)-(p-5/9)^2) := by
  unfold loss
  ring

theorem spectral {p V Z d : ℝ} (hp : 5/9 ≤ p) (hi : p ≤ 3/4)
    (g : d/5400+|p-5/9|/72 ≤ loss p (p^2+V) (p^3-Z)) :
    Z+2/9*V+1/8*(p-5/9)+d/5400 ≤ 2/243 := by
  rw [centered,abs_of_nonneg (sub_nonneg.mpr hp)] at g
  have b : 1/8 ≤ 35/81-13/9*(p-5/9)-(p-5/9)^2+1/72 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hp)]
  linarith only [g,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hp)]

theorem topBound {x V Z : ℝ} (budget : Z+2/9*V ≤ 2/243)
    (v : x^2 ≤ V) (z : x^3 ≤ Z) : x < 149/1000 := by
  by_contra! h
  have q : (149/1000:ℝ)^2 ≤ x^2 := by nlinarith
  have c : (149/1000:ℝ)^3 ≤ x^3 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg x),q]
  linarith

#print axioms mix
#print axioms edits
#print axioms testFive
#print axioms finiteVersion
#print axioms shape
#print axioms balance
#print axioms editCost
#print axioms totalCost
#print axioms reverseCost
#print axioms centered
#print axioms spectral
#print axioms topBound
end Spectra
