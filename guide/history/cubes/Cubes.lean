import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Cubes
set_option maxHeartbeats 1000000

lemma pair_balance {a u f g b : ℝ} (hyp : 5/9 < 1-b-2*g-3*(1/9-(2/3-a)/3+u))
    (id : f = 1/9+(2/3-a)-b-2*g) : 3*u < f := by linarith

lemma colorSize {p q r : ℝ} (sum : p+q+r=1)
    (h : p^2+q^2+r^2 ≤ 1/3+16/1000+43/5000) :
    1/5 ≤ p ∧ p ≤ 7/15 := by
  constructor <;> nlinarith [sq_nonneg (q-r), congrArg (fun z : ℝ => z^2)
    (show q+r=1-p by linarith)]

lemma pointwise {g b s j u y : ℝ}
    (localDeg : 5/9 ≤ 1-b^2-2*g-(s+1/3)^2-2*(j/3+y))
    (indeg : j=2/3-b-s) (i : 0 ≤ j)
    (up : 0 ≤ u) (cs : y^2 ≤ j*u) (hu : 3*u < 19/20000) :
    (b-77/240)^2+2*g < 107/5000 := by
  have aux : -2*y ≤ j/40+40*u := by
    rcases i.eq_or_lt with h|h
    · have := sq_nonneg y
      subst j
      nlinarith
    · apply le_of_mul_le_mul_left _ h
      nlinarith [sq_nonneg (j+40*y)]
  nlinarith [sq_nonneg (s+1/80)]

lemma roundAtom {a x : ℝ} (ha : 1/5 ≤ a) (hx : 0 ≤ x) (h : x ≤ a) :
    (1/5)*min x (a-x) ≤ 2*x*(a-x) := by
  rcases le_total x (a-x) with e|e
  · rw [min_eq_left e]
    nlinarith [mul_nonneg hx (show 0 ≤ 2*(a-x)-1/5 by linarith)]
  · rw [min_eq_right e]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*x-1/5 by linarith)]

theorem rounding {b g d p : ℝ}
    (loc : (b-77/240)^2+2*g < 107/5000)
    (estimate : 1/5*d ≤ 2*g+43/5000)
    (a : b-p ≤ d) (a' : p-b ≤ d) :
    d < 3/20 ∧ 0 < p ∧ p < 8/15 := by
  refine ⟨?_,?_,?_⟩
  · linarith [sq_nonneg (b-77/240)]
  · linarith [sq_nonneg (b-77/240+1/10)]
  · linarith [sq_nonneg (b-77/240-1/10)]

lemma expansion {u v w t : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : t ≤ 2*v*w) :
    -3*(v+w-u)^2+6*(u^2+v^2+w^2)+2*t ≤ 3*(u+v+w)^2 := by
  nlinarith [mul_nonneg hv hw]

lemma ideal {a b c : ℝ} (mass : a+b+c=1) (l : ℝ) (h : l=1/3-c) (_hl : 0 ≤ l) :
    a^2-a^3+(b^2-b^3)+(c^2-c^3)-2/9 = 3/4*l^3-3/4*l*(a-b)^2 := by
  have k : a=1-b-c := by linarith
  rw [k,h]
  ring

-- Summing stationarity on both sides and retaining the internal terms.
theorem robust {ha hb va vb da db ka kb kx ε t : ℝ}
    (p : 0 ≤ ha) (pt : t ≤ 1) (v : 0 ≤ va) (w : 0 ≤ vb)
    (d : 0 ≤ da) (_e : 0 ≤ db) (a : 0 ≤ ka) (_b : 0 ≤ kb) (x : 0 ≤ kx) (y : 0 ≤ ε)
    (st : 2*(ha+hb) = 3*(va+vb+2*(da+db))+5*(ka+kb+kx)+ε)
    (side : 2*va+vb+4*db+2*da+3*kb+5/2*kx ≤ 2*ha)
    (lt : va+vb+2*(da+db)+5/2*(ka+kb+kx)+ε < 1/3) :
    4*(hb+db+ka+2*kb)+va+2*t*ha < 2-4*kx := by
  linarith [mul_nonneg (sub_nonneg.mpr pt) p]

theorem transfer {l a b p f u d k m : ℝ} (_hl : 0 ≤ l) (hh : l ≤ 2/15)
    (hk : 0 ≤ k) (_hm : 0 ≤ m)
    (cost : f ≤ 3/4*l^3-3/4*l*(a-b)^2 -2*k-6/5*m+9/10*(k+m))
    (bridge : l^3/3 ≤ u+2*d+5/2*l*k)
    (id : p-5/9=f-3*u-9/2*d) :
    p + 3/4*u + 7/20*k + 3/10*m + 3/4*l*(a-b)^2 ≤ 5/9 := by
  linarith [mul_le_mul_of_nonneg_right hh hk]

theorem strict {l p f u d : ℝ} (hl : 0 < l) (hu : 0 ≤ u)
    (cost : f ≤ 3/4*l^3)
    (clean : 11/30*l^3 ≤ u+2*d)
    (id : p-5/9=f-3*u-9/2*d) : p < 5/9 := by
  linarith [pow_pos hl 3]

theorem discount {p raw e u q : ℝ} (id : p=raw+e-u-q)
    (bound : raw-3/4*q ≤ 5/9) :
    p + u + q/4 ≤ 5/9 + e := by linarith

theorem cut {a b c d : ℝ}
    (sa : 0 ≤ a) (sb : 0 ≤ b) (sc : 0 ≤ c) (sd : 0 ≤ d)
    (sum : 3/4 ≤ a+b+c+d) :
    1 ≤ min 1 (4*a/3) + min 1 (4*b/3) + min 1 (4*c/3) + min 1 (4*d/3) := by
  simp only [min_def]
  split_ifs <;> linarith

theorem two {x a b : ℝ} (hx : x < 1) :
    (a * b / (1-x)) * (1-x) = a*b := by
  exact div_mul_cancel₀ _ (sub_pos.mpr hx).ne'

theorem polar {I : Type} [Fintype I] (w : I → ℝ) (M : I → I → ℝ) (l : ℝ)
    (pos : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    (rows : ∀ i j, l ≤ (M i j + M j i)/2) :
    l ≤ ∑ i, w i * ∑ j, w j * ((M i j + M j i)/2) := by
  have aux (f : I → ℝ) (h : ∀ i, l ≤ f i) : l ≤ ∑ i, w i * f i := by
    calc
      l = ∑ i, w i * l := by rw [← Finset.sum_mul, one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (pos i)
  apply aux
  intro i
  exact aux _ (rows i)

theorem finite_error {l n s u v p E : ℝ} (_h : 0 ≤ l) (hl : l ≤ 2*n/15)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 ≤ n)
    (bound : 6*s ≤ 3*(E-p) - 11/10*n*u - 3/10*n*v + 4*(u+v))
    (rob : l^3/3 ≤ p+5/2*l*u) :
    6*s ≤ 3*E-l^3 - (n/10-4)*(u+v) := by
  linarith [mul_le_mul_of_nonneg_right hl hu, mul_nonneg hn hv]

#print axioms finite_error
#print axioms colorSize
#print axioms pointwise
#print axioms roundAtom
#print axioms rounding
#print axioms expansion
#print axioms ideal
#print axioms robust
#print axioms transfer
#print axioms strict
#print axioms discount
#print axioms cut
#print axioms two
#print axioms polar
end Cubes
