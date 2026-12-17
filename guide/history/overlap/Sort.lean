import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Orders
noncomputable section
set_option maxHeartbeats 3000000

def F (x : ℝ) := (max x 0)^3/3

lemma upper {x y : ℝ} (h : x ≤ y) :
    F y-F x ≤ (y-x)*(max y 0)^2 := by
  unfold F
  rcases le_total y 0 with a|a
  · rw [max_eq_right a,max_eq_right (h.trans a)]; simp
  rw [max_eq_left a]
  rcases le_total x 0 with b|b
  · rw [max_eq_right b]
    linarith only [mul_nonpos_of_nonpos_of_nonneg b (sq_nonneg y),
      show 0 ≤ y^3 by positivity]
  rw [max_eq_left b]
  linarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ 2*y+x by positivity)]

lemma lower {x y : ℝ} (h : x ≤ y) :
    (y-x)*(max x 0)^2 ≤ F y-F x := by
  unfold F
  rcases le_total x 0 with a|a
  · rw [max_eq_right a]
    have h₀ : 0 ≤ max y 0 := le_max_right _ _
    linarith only [show 0 ≤ (max y 0)^3 by positivity]
  rw [max_eq_left a,max_eq_left (a.trans h)]
  linarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y+2*x by linarith)]

def D (x y u : ℝ) := F (y-u)-F (x-u)

lemma mono {x y u v : ℝ} (h : x ≤ y) (hu : u ≤ v) :
    D x y v ≤ D x y u := by
  unfold D
  rcases le_total v x with a|a
  · have h₁ : (u+v) ≤ x+y := by linarith
    unfold F
    rw [max_eq_left (by linarith : 0 ≤ y-v),max_eq_left (by linarith : 0 ≤ x-v),
      max_eq_left (by linarith : 0 ≤ y-u),max_eq_left (by linarith : 0 ≤ x-u)]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr hu)) (sub_nonneg.mpr h₁)]
  have f : F (x-v) = 0 := by unfold F; rw [max_eq_right (by linarith)]; norm_num
  rw [f]
  rcases le_total x u with b|b
  · have f' : F (x-u) = 0 := by unfold F; rw [max_eq_right (by linarith)]; norm_num
    rw [f']
    have h₁ : 0 ≤ (y-u-(y-v))*(max (y-v) 0)^2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [h₁,lower (show y-v ≤ y-u by linarith)]
  have l : 0 ≤ (y-x-(y-v))*(max (y-v) 0)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have r := lower (show y-v ≤ y-x by linarith)
  have r' := lower (show y-x ≤ y-u by linarith)
  rw [max_eq_left (sub_nonneg.mpr h)] at r'
  unfold F at *
  rw [max_eq_left (sub_nonneg.mpr b)]
  have j := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (y-x)*(x-u)+(x-u)^2 by
      have hh := sub_nonneg.mpr h
      have hb := sub_nonneg.mpr b
      positivity)
  rw [max_eq_left (show 0 ≤ y-u by linarith)]
  linarith only [l,r,j,show max (y-x) 0 = y-x from max_eq_left (by linarith),
    show (max (y-x) 0)^3 = (y-x)^3 by rw [max_eq_left (by linarith)]]

lemma lipschitz {x y u v : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hu : 0 ≤ u) (hv : u ≤ v) :
    D x y u-D x y v ≤ (v-u)*(y^2-x^2) := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
      D x y a-D x y b ≤ (b-a)*(y^2-x^2) := by
    unfold D F
    rw [max_eq_left (by linarith : 0 ≤ y-b),max_eq_left (by linarith : 0 ≤ x-b),
      max_eq_left (by linarith : 0 ≤ y-a),max_eq_left (by linarith : 0 ≤ x-a)]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr hab)) (show 0 ≤ a+b by linarith)]
  have aux' (a b : ℝ) (ha : x ≤ a) (hab : a ≤ b) :
      D x y a-D x y b ≤ (b-a)*(y^2-x^2) := by
    have hl : (max (y-a) 0)^2 ≤ y^2-x^2 := by
      have h₁ : max (y-a) 0 ≤ y-x := max_le (by linarith) (by linarith)
      nlinarith [le_max_right (y-a) (0:ℝ)]
    have f (s : ℝ) (hs : x ≤ s) : F (x-s) = 0 := by
      unfold F; rw [max_eq_right (by linarith)]; norm_num
    unfold D
    rw [f a ha,f b (ha.trans hab)]
    linarith only [upper (show y-b ≤ y-a by linarith),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hab)]
  rcases le_total v x with a|a
  · exact aux u v hu hv a
  rcases le_total x u with b|b
  · exact aux' u v b hv
  linarith only [aux u x hu b le_rfl,aux' x v le_rfl a]

def cost (a w x : ℝ) := a*x^2+F (x-w)

theorem swap {a b u v x y : ℝ} (ha : a ≤ b) (hu : 0 ≤ u) (hd : v-u ≤ b-a)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    cost a u y+cost b v x ≤ cost a u x+cost b v y := by
  have h₁ : 0 ≤ y^2-x^2 := by nlinarith
  unfold cost
  rcases le_total u v with h|h
  · have m := lipschitz hx hy hu h
    unfold D at m
    linarith only [m,mul_le_mul_of_nonneg_right hd h₁]
  · have m := mono hy h
    unfold D at m
    linarith only [m,mul_nonneg (sub_nonneg.mpr ha) h₁]

-- Three ascending sources and destinations. Handles both 3-cycles.
theorem cycles (c : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j k l, i ≤ j → k ≤ l → c i l+c j k ≤ c i k+c j l) :
    c 0 1+c 1 2+c 2 0 ≤ c 0 0+c 1 1+c 2 2 ∧
    c 0 2+c 1 0+c 2 1 ≤ c 0 0+c 1 1+c 2 2 := by
  constructor
  · linarith only [h 1 2 0 2 (by decide) (by decide),h 0 1 0 1 (by decide) (by decide)]
  · linarith only [h 0 1 0 2 (by decide) (by decide),h 1 2 1 2 (by decide) (by decide)]
#print axioms upper
#print axioms lower
#print axioms mono
#print axioms lipschitz
#print axioms swap
#print axioms cycles
end
end Orders

namespace Orders
noncomputable section
set_option maxHeartbeats 3000000

lemma bump {x z d : ℝ} (hx : 0 ≤ x) (hz : z ≤ x) (hd : 0 ≤ d) :
    F (z+d)-2*F z+F (z-d) ≤ 2*x*d^2+d^3/3 := by
  rcases le_total z 0 with a|a
  · have h : F (z+d) ≤ F d := by
      have q := lower (show z+d ≤ d by linarith)
      linarith only [q,mul_nonneg (show 0 ≤ d-(z+d) by linarith) (sq_nonneg (max (z+d) 0))]
    unfold F at *
    rw [max_eq_right a,max_eq_right (by linarith : z-d ≤ 0)]
    rw [max_eq_left hd] at h
    linarith only [h,mul_nonneg hx (sq_nonneg d)]
  unfold F
  rw [max_eq_left a,max_eq_left (add_nonneg a hd)]
  rcases le_total d z with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg d),show 0 ≤ d^3 by positivity]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg d),
      mul_nonneg (mul_nonneg a hd) (sub_nonneg.mpr h),show 0 ≤ z^3 by positivity]

theorem sharpSwap {a b u v x y : ℝ} (ha : a ≤ b) (hu : 0 ≤ u)
    (hd : v-u ≤ b-a) (hx : 0 ≤ x) (hy : x+(b-a) ≤ y) :
    cost a u y+cost b v x+2*(b-a)^3/3 ≤ cost a u x+cost b v y := by
  have hh := sub_nonneg.mpr ha
  have hw : x ≤ x+(b-a) := by linarith
  have h := swap ha hu hd (add_nonneg hx hh) hy
  have k := mono hw (show v ≤ u+(b-a) by linarith)
  have e := bump hx (show x-u ≤ x by linarith) hh
  unfold cost at *
  unfold D at k
  rw [show x+(b-a)-(u+(b-a))=x-u by ring,show x-(u+(b-a))=x-u-(b-a) by ring] at k
  rw [show x+(b-a)-u=x-u+(b-a) by ring] at h
  linarith only [h,k,e]

theorem sharpCycles (c : Fin 3 → Fin 3 → ℝ) (p q : ℝ) (h : 0 ≤ p+q)
    (h₁ : c 0 1+c 1 0+2*p^3/3 ≤ c 0 0+c 1 1)
    (h₂ : c 1 2+c 2 1+2*q^3/3 ≤ c 1 1+c 2 2)
    (h₃ : c 1 2+c 2 0+2*q^3/3 ≤ c 1 0+c 2 2)
    (h₄ : c 0 2+c 1 0+2*p^3/3 ≤ c 0 0+c 1 2) :
    c 0 1+c 1 2+c 2 0+(p+q)^3/6 ≤ c 0 0+c 1 1+c 2 2 ∧
    c 0 2+c 1 0+c 2 1+(p+q)^3/6 ≤ c 0 0+c 1 1+c 2 2 := by
  constructor <;> linarith [mul_nonneg h (sq_nonneg (p-q))]
#print axioms bump
#print axioms sharpSwap
#print axioms sharpCycles
end
end Orders
