import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Overlap
noncomputable section
open Finset
set_option maxHeartbeats 2400000

-- Mean face density, probability of a 4-tuple with one or two faces,
-- and second moment of codegree.
theorem density {p r s : ℝ} (h : 10*p ≤ 6+5*r)
    (he : 2*r = 8*p-12*s) (hs : p^2 ≤ s) : p ≤ 129/200 := by
  by_contra! hp
  linarith only [h,he,hs,hp,sq_nonneg (p-129/200)]

theorem union {x y z m n c p : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hx : y ≤ x) (hw : z ≤ x)
    (hm : x+y ≤ m) (hn : x+z ≤ n)
    (hc : m^2+n^2+c^2 ≤ p+x^2+y^2+z^2) :
    m^2+n^2+2*c^2 ≤ 2*p := by
  have h₁ : (x+y)^2 ≤ m^2 := by nlinarith
  have h₂ : (x+z)^2 ≤ n^2 := by nlinarith
  linarith only [h₁,h₂,hc,mul_le_mul_of_nonneg_right hx hy,
    mul_le_mul_of_nonneg_right hw hz,sq_nonneg y,sq_nonneg z]

theorem triangle {m n c p t u v G H I B b : ℝ}
    (hc : m^2+n^2+2*c^2 ≤ 2*p)
    (he : 2*t*G+2*u*H+2*v*I = t^2+u^2+v^2-2*(t*m+u*n+v*c)+2*p)
    (hg : 0 ≤ G) (hh : 0 ≤ H) (hi : 0 ≤ I)
    (ht : t ≤ B) (hu : u ≤ B) (hv : v ≤ B) (hb : 0 ≤ b) (hw : b ≤ v) :
    b^2 ≤ 4*B*(G+H+I) := by
  have h₁ : b^2 ≤ v^2 := by nlinarith
  linarith only [hc,he,h₁,sq_nonneg (t-m),sq_nonneg (u-n),sq_nonneg (v-2*c),
    mul_le_mul_of_nonneg_right ht hg,mul_le_mul_of_nonneg_right hu hh,
    mul_le_mul_of_nonneg_right hv hi]

-- Normalized by the clique mass, B = ambient mass/clique mass.
theorem clique {B h R G : ℝ} (hb : 1 ≤ B)
    (hp : 0 ≤ h) (hh : h ≤ 43/200) (hg : 0 ≤ G)
    (hr : 1/2-h+(B-1)*h ≤ R) (hi : h ≤ 4*B*G) :
    271/800 ≤ R+G := by
  have hc : h ≤ 4*G+4*(B-1)*h := by
    rcases le_total h G with l|l
    ·
      linarith only [l,hg,mul_nonneg (sub_nonneg.mpr hb) hp]
    · linarith only [hi,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hb)]
  linarith only [hh,hc,hr]

-- Weighted charging for a family of tight sets, in descending mass order.
theorem unionStep {oldN oldW N W interN interW : ℝ}
    (old : oldN ≤ oldW) (tight : N = W) (cap : interW ≤ interN) :
    oldN+N-interN ≤ oldW+W-interW := by linarith

theorem incidence {v b r J : ℝ} (hv : 0 ≤ v) (hb : b ≤ v) (hr : r ≤ b)
    (hj : v*(v-r)^2 + (v-b)*v*r ≤ J) :
    v^2*(v-b) ≤ J := by
  linarith only [hj,mul_nonneg hv (mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ v-r by linarith))]

theorem deposit {v b J R : ℝ} (h : b ≤ v) (hb : 0 ≤ b)
    (hj : v^2*(v-b) ≤ J) (hr : 271*b^3/800 ≤ R) :
    v^3/3+v^3/200 ≤ J+R := by
  have hh := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (v-b))
  have h₁ := mul_nonneg (sq_nonneg (v-b)) hb
  have h₂ := mul_nonneg hb (sq_nonneg (b-18*(v-b)))
  linarith only [hj,hr,hh,h₁,h₂]

theorem anchor {a v s n μ w : ℝ} (h : n ≤ a-s+w)
    (hu : a-v-μ ≤ n-w) : s ≤ v+μ := by linarith

theorem nodal {h q a v s : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hh : h ≤ a*s^2-2*s^3/3) (hq : (a-v)*s^2 ≤ q) :
    h-q ≤ v^3/3 := by
  linarith only [hh,hq,mul_nonneg (sq_nonneg (s-v)) (show 0 ≤ 2*s+v by positivity)]

theorem cycle {nA nB nC a b c p R e : ℝ}
    (ha : nA+a^3/3+a^3/200 ≤ c^3/3)
    (hb : nB+b^3/3+b^3/200 ≤ a^3/3)
    (hc : nC+c^3/3+c^3/200 ≤ b^3/3)
    (id : 9*p-5+2*R ≤ nA+nB+nC+e) :
    9*p-5+2*R+(a^3+b^3+c^3)/200 ≤ e := by linarith

#print axioms density
#print axioms union
#print axioms triangle
#print axioms clique
#print axioms unionStep
#print axioms incidence
#print axioms deposit
#print axioms anchor
#print axioms nodal
#print axioms cycle
end
end Overlap

namespace Overlap
open Finset
-- Clipped node bound for unequal clique masses.
theorem clipped {a w s h q : ℝ} (hs : 0 ≤ s)
    (hh : h ≤ a*s^2-2*s^3/3) (hq : w*s^2 ≤ q) :
    h-q ≤ (max (a-w) 0)^3/3 := by
  have hy : 0 ≤ max (a-w) 0 := le_max_right _ _
  linarith only [hh,hq,mul_le_mul_of_nonneg_right (le_max_left (a-w) (0:ℝ)) (sq_nonneg s),
    mul_nonneg (sq_nonneg (s-max (a-w) 0))
      (show 0 ≤ 2*s+max (a-w) 0 by positivity)]

-- Source t, target a.
theorem balance {a t v w s e d h H q J R m L : ℝ}
    (hc : H = h + (1-a)*a^2 + (1-a)*(d+e) - J)
    (hd : v^3/3+v^3/200 ≤ J)
    (hq : h-q ≤ (max (a-w) 0)^3/3)
    (hm : m ≤ t*(a^2+d+e)-q+R)
    (hl : L ≤ H-(a^2+d+e)+m+s) :
    L+v^3/3+v^3/200 ≤ (t-a)*(a^2+d+e)+(max (a-w) 0)^3/3+R+s := by
  linarith

-- Charge a nested finite family by the sum of prefix bounds.
theorem layer {n : ℕ} (x y c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (he : ∀ i, ∑ j ∈ univ.filter (· ≤ i), x j ≤ ∑ j ∈ univ.filter (· ≤ i), y j) :
    ∑ i, c i * ∑ j ∈ univ.filter (· ≤ i), x j ≤
    ∑ i, c i * ∑ j ∈ univ.filter (· ≤ i), y j :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hc i)

#print axioms clipped
#print axioms balance
#print axioms layer
end Overlap
