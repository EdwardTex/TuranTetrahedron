import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- The measure and extraction steps of the argument are external.
This file handles the local inequalities and finite weighted consequence. -/
namespace Rim
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

theorem capHalf {d j m : ℝ} (hi : j + 2*d ≤ m^2) (lo : j ≤ 2*d) :
    2*j ≤ m^2 := by linarith

theorem disjoint {X : Type} (b : X → X → Prop)
    (anti : ∀ x z, b x z → b z x → False) (u : X → Prop)
    (H : X → X → X → Prop) (y : X)
    (symm : ∀ x z, H x y z → H z y x)
    (sub : ∀ x, u x → ∀ z, H x y z → b x z)
    {i j : X} (hi : u i) (hj : u j) (h : H i y j) : False :=
  anti i j (sub i hi j h) (sub j hj i (symm i j h))

/-- Written with t>0, before taking any limit. -/
theorem tilt {t delta u rho b e g c : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u)
    (budget : -3*t*delta + 3*t^2*(-b + 2*(u*g - e)) + t^3*c ≤ 0)
    (norm : b ≤ 3*rho + u^2)
    (up : u ≤ g) (down : e ≤ 0) (rem : -8 ≤ c) :
    t*u^2 ≤ delta + 3*t*rho + (8/3)*t^2 := by
  have h : u^2 - 3*rho ≤ -b + 2*(u*g-e) := by
    linarith only [norm,down,mul_le_mul_of_nonneg_left up hu]
  apply le_of_mul_le_mul_left _ (show 0 < 3*t by positivity)
  linarith only [budget,mul_le_mul_of_nonneg_left h (sq_nonneg t),
    mul_le_mul_of_nonneg_left rem (show 0 ≤ t^3 by positivity)]

theorem vanish {u : ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ t rho : ℝ, 0 < t ∧ rho ≤ ε ∧ t ≤ ε ∧
      t*u^2 ≤ 0 + 3*t*rho + (8/3)*t^2) : u = 0 := by
  by_contra h
  have hpos : 0 < u^2 := sq_pos_of_ne_zero h
  obtain ⟨t,r,ht,hr,he,hb⟩ := approx (u^2/6) (by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left hr ht.le,
    mul_le_mul_of_nonneg_left he ht.le,mul_pos ht hpos]

/-- Scalar form of the Young inequality used on the two Hilbert vectors. -/
theorem gram {r c g u : ℝ} (h : 0 ≤ 4*r-4*u*c+u^2*g) (hc : g ≤ 2/3) :
    r+2*u*c+u^2*g ≤ 3*r+u^2 := by
  linarith only [h,mul_le_mul_of_nonneg_left hc (sq_nonneg u)]

theorem remainder {u p c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hp : p ≤ 1)
    (h : -1-3*u^2 -6*u + 3*u - p*u^3 ≤ c) : -8 ≤ c := by
  have h2 := pow_le_one₀ hu hu' (n:=2)
  have h3 := pow_le_one₀ hu hu' (n:=3)
  linarith only [h,hu',h2,h3,mul_le_mul_of_nonneg_right hp (show 0 ≤ u^3 by positivity)]

variable {X : Type}
structure Pattern (X : Type) where
  H : X → X → X → Prop
  D : X → X → Prop
  A : X → X → Prop
  rot : ∀ x y z, H x y z → H y z x
  swap : ∀ x y z, H x y z → H y x z
  anti : ∀ x y, D x y → D y x → False
  source : ∀ x y z, H x y z → D x y → D x z → False
  avoid : ∀ x y, A x y → ¬ D x y ∧ ¬ D y x
  row : ∀ x y z, A x y → H x y z → D x z

namespace Pattern
variable (P : Pattern X)
def R (x y : X) := P.A x y ∨ P.A y x

theorem outside {x y : X} (h : P.R x y) : ¬P.D x y ∧ ¬P.D y x := by
  rcases h with h|h
  · exact P.avoid _ _ h
  · exact (P.avoid _ _ h).symm

theorem single {x y z : X} (h : P.H x y z) (a : P.R x y) (b : P.R x z) : False := by
  have hz := P.rot _ _ _ (P.swap _ _ _ h)
  rcases a with a|a
  · exact (P.outside b).1 (P.row x y z a h)
  rcases b with b|b
  · exact (P.avoid y x a).2 (P.row x z y b hz)
  · exact P.anti y z (P.row y x z a (P.swap _ _ _ h))
      (P.row z x y b (P.rot _ _ _ (P.rot _ _ _ h)))

def I (p : Prop) : ℝ := if p then 1 else 0
theorem point (x y z : X) :
    I (P.H x y z) + I (P.D x y)*I (P.D x z) + I (P.D y x)*I (P.D y z) +
    I (P.D z x)*I (P.D z y) + I (P.R x y)*I (P.R x z) ≤ 1 := by
  by_cases a : P.R x y ∧ P.R x z
  · simp [I,a.1,a.2,(P.outside a.1).1,(P.outside a.1).2,(P.outside a.2).2,
      show ¬P.H x y z from fun h => P.single h a.1 a.2]
  have zero (p q : Prop) (h : ¬(p ∧ q)) : I p * I q = 0 := by
    by_cases e : p
    · simp [I,show ¬q from fun f => h ⟨e,f⟩]
    · simp [I,e]
  rw [zero _ _ a]
  by_cases b : P.D x y ∧ P.D x z
  · simp [I,b.1,b.2,(show ¬ P.D y x from P.anti _ _ b.1),(show ¬ P.D z x from P.anti _ _ b.2),
      show ¬P.H x y z from fun h => P.source x y z h b.1 b.2]
  rw [zero _ _ b]
  by_cases c : P.D y x ∧ P.D y z
  · simp [I,c.1,c.2,(show ¬ P.D z y from P.anti _ _ c.2),
      show ¬P.H x y z from fun h => P.source y x z (P.swap _ _ _ h) c.1 c.2]
  rw [zero _ _ c]
  by_cases d : P.D z x ∧ P.D z y
  · simp [I,d.1,d.2,
      show ¬P.H x y z from fun h => P.source z x y (P.rot _ _ _ (P.rot _ _ _ h)) d.1 d.2]
  rw [zero _ _ d]
  simp [I]; split <;> norm_num
end Pattern
end
end Rim

namespace Rim
noncomputable section
open scoped Classical
variable {X : Type} [Fintype X]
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
theorem exAv (w : X → ℝ) (v : X → ℝ) (f : X → X → ℝ) :
    av w (fun i => av v (f i)) = av v (fun j => av w (fun i => f i j)) := by
  simp only [av,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring


theorem mono {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {f g : X → ℝ} (hf : ∀ i, f i ≤ g i) : av w f ≤ av w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i)

theorem square {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (f : X → ℝ) : (av w f)^2 ≤ av w (fun i => f i ^ 2) := by
  have e := mono hw (fun i => show (2 * av w f) * f i ≤ f i ^ 2 + (av w f)^2
                             by nlinarith [sq_nonneg (f i - av w f)])
  rw [left,plus,con hn] at e
  linarith only [e]

def tri (w : X → ℝ) (f : X → X → X → ℝ) :=
  av w fun i => av w fun j => av w (f i j)

theorem turn (w : X → ℝ) (f : X → X → X → ℝ) :
    tri w (fun i j k => f j k i) = tri w f := by
  unfold tri
  rw [exAv w w (fun i j => av w (fun k => f j k i))]
  exact congrArg (av w) (funext fun j => exAv w w (fun i k => f j k i))

open Pattern
def rate (w : X → ℝ) (D : X → X → Prop) := av w fun i => av w fun j => I (D i j)
def wedge (D : X → X → Prop) (x y z : X) := I (D x y)*I (D x z)
def dens (w : X → ℝ) (P : Pattern X) := tri w (fun i j k => I (P.H i j k))

theorem wedgeBound {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (D : X → X → Prop) : rate w D ^ 2 ≤ tri w (wedge D) := by
  unfold tri wedge
  simp only [left,right,← pow_two]
  exact square hw hn (fun i => av w (fun j => I (D i j)))

theorem count {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (P : Pattern X) :
    dens w P + 3*(rate w P.D)^2 + (rate w P.R)^2 ≤ 1 := by
  have h := mono hw (fun x => mono hw (fun y => mono hw (fun z => P.point x y z)))
  simp only [plus,con hn] at h
  have i := turn w (wedge P.D)
  have j := turn w (fun x y z => wedge P.D y z x)
  have a : tri w (fun x y z => I (P.D y x)*I (P.D y z)) = tri w (wedge P.D) := by
    conv_lhs => arg 2; ext x y z; rw [mul_comm]
    exact i
  have b : tri w (fun x y z => I (P.D z x)*I (P.D z y)) = tri w (wedge P.D) :=
    j.trans i
  have q := wedgeBound hw hn P.D
  have r := wedgeBound hw hn P.R
  unfold dens tri wedge at *
  linarith only [h,a,b,q,r]

theorem bound {p r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q)
    (h : p + 3*q^2 + r^2 ≤ 1) : p + 4/9*(2*q+r)^2 ≤ 1 := by
  have a : 0 ≤ (q-r)*(11*q-5*r) := mul_nonneg (by linarith) (by linarith)
  linarith only [a,h]

theorem covered {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (P : Pattern X)
    (maximal : ∀ i (s : X → Prop), (∀ j k, s j → s k → P.H i j k → False) →
      av w (fun j => I (s j)) ≤ av w (fun j => I (P.D i j)))
    (full : 2*rate w P.D + rate w P.R = 1) : dens w P ≤ 5/9 := by
  have nonneg : 0 ≤ rate w P.R := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hw j)
    unfold I
    by_cases e : P.R i j <;> simp [e]
  have cmp : rate w P.R ≤ rate w P.D := mono hw (fun i =>
    maximal i (P.R i) (fun j k a b h => P.single h a b))
  have e := bound nonneg cmp (count hw hn P)
  rw [full] at e
  linarith
end

#print axioms capHalf
#print axioms disjoint
#print axioms tilt
#print axioms vanish
#print axioms gram
#print axioms remainder
#print axioms Pattern.outside
#print axioms Pattern.single
#print axioms Pattern.point
#print axioms square
#print axioms turn
#print axioms wedgeBound
#print axioms count
#print axioms bound
#print axioms covered
end Rim

namespace Rim
-- A quantitative form of the two disjoint exclusions.
theorem charge {p q r η v w g : ℝ}
    (loss : p + 3*(q^2+v) + r^2+w+2*g ≤ 1)
    (gap : η = 1-2*q-r) :
    p-5/9 + (q-r)*(11*q-5*r)/9 + 3*v+w+2*g ≤ (8*η-4*η^2)/9 := by
  rw [gap]
  linarith only [loss]

theorem threshold {p q r : ℝ} (hr : 0 ≤ r) (hq : r ≤ q)
    (hp : 5/9 ≤ p) (loss : p+3*q^2+r^2 ≤ 1) : r ≤ 1/3 := by
  nlinarith [sq_le_sq₀ hr (by linarith : 0 ≤ q) |>.mpr hq]

theorem forced {p q r η v w g : ℝ}
    (hr : 0 ≤ r) (hq : r ≤ q) (hp : 5/9 ≤ p)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (loss : p+3*(q^2+v)+r^2+w+2*g ≤ 1)
    (gap : η = 1-2*q-r) (close : η = 0) :
    p = 5/9 ∧ q = 1/3 ∧ r = 1/3 ∧ v = 0 ∧ w = 0 ∧ g = 0 := by
  have e := charge loss gap
  rw [close] at e
  have z := mul_nonneg (sub_nonneg.mpr hq) (by linarith : 0 ≤ 11*q-5*r)
  have s : q=r := by
    by_contra n
    have b : r < q := lt_of_le_of_ne hq (Ne.symm n)
    have j := mul_pos (sub_pos.mpr b) (by linarith : 0 < 11*q-5*r)
    linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

-- If an arc x → y is present in a repeated-type model,
-- O_x plus the point x is independent in the intersection.
theorem enlarge {X : Type} (H : X → X → X → Prop)
    (hs : ∀ x y z, H x y z → H y x z)
    (hc : ∀ x y z, H x y z → H y z x)
    (ban : ∀ i j k l, H i j k → H i j l → H i k l → H j k l → False)
    {x y : X} (e : H x x y) (a b : X)
    (ha : H x x a ∨ a=x) (hb : H x x b ∨ b=x)
    (h : H x a b) (f : H y a b) : False := by
  rcases ha with ha|rfl
  · rcases hb with hb|rfl
    · exact ban _ _ _ _ ha hb h h
    · have t := hc _ _ _ (hc _ _ _ f)
      exact ban _ _ _ _ e ha t t
  · have t := hs _ _ _ f
    exact ban _ _ _ _ e h t t

#print axioms charge
#print axioms threshold
#print axioms forced
#print axioms enlarge
end Rim
