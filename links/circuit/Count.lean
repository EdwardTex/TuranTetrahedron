import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Circuit
noncomputable section
set_option maxHeartbeats 1500000
open Real

lemma two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*√(a*b) ≤ a+b := by
  rw [Real.sqrt_mul ha]
  linarith [sq_nonneg (√a - √b),Real.sq_sqrt ha,Real.sq_sqrt hb]

lemma four (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4*√(√(a*b*(c*d))) ≤ a+b+c+d := by
  rw [Real.sqrt_mul (mul_nonneg ha hb) (c*d)]
  linarith [two a b ha hb,two c d hc hd,two _ _ (sqrt_nonneg (a*b)) (sqrt_nonneg (c*d))]

-- The reciprocals are the densities of the sequential drawing procedures.
theorem sampling (a b c d e w : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hw : 0 ≤ w) (inv : a*b*c*d*e*w=1) :
    6 ≤ w/5184 + 4*a+6*b+6*c+6*d+6*e := by
  have A := four (4*a) (6*b) (6*c) (6*d) (by linarith) (by linarith) (by linarith) (by linarith)
  have B := four (6*e) (w/5184) 1 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
  let x := 4*a*(6*b)*(6*c*(6*d))
  let y := 6*e*(w/5184)*(1*1)
  have hx : 0 ≤ x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have xy : x*y=1 := by unfold x y; linarith
  have h : √(√x)*√(√y)=1 := by
    rw [← Real.sqrt_mul (sqrt_nonneg _),← Real.sqrt_mul hx,xy,Real.sqrt_one,Real.sqrt_one]
  have p := two _ _ (sqrt_nonneg (√x)) (sqrt_nonneg (√y))
  rw [h,Real.sqrt_one] at p
  unfold x y at p
  linarith

theorem charge (a b w : ℝ) (upper : 2*a + 3*b ≤ 30)
    (lower : 12*6 ≤ w/5184+4*a+6*b) : 12*5184 ≤ w := by linarith

theorem excess (p f h : ℝ) (hp : 5/9 ≤ p) (seed : p-2959345/1000000*f ≤ 486897/1000000)
    (cycle : 5184*h ≤ 120) : 1/20000 < f-h := by linarith

theorem cyclic (f h bad z : ℝ) (diff : 1/20000 < f-h)
    (cover : f ≤ h + bad + 240*z/27) :
    1/20000 < bad + 80/9*z := by linarith

theorem mates (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (sum : x+y+z ≤ 1) : 27*x*y*z ≤ 1 := by
  linarith [mul_nonneg hz (sq_nonneg (x-y)),
    mul_nonneg hz (mul_nonneg (sub_nonneg.mpr sum) (show 0 ≤ 1-z+x+y by linarith)),
    mul_nonneg (show 0 ≤ 4-3*z by linarith) (sq_nonneg (1-3*z))]

#print axioms sampling
#print axioms charge
#print axioms excess
#print axioms cyclic
#print axioms mates
end
end Circuit

namespace Circuit
noncomputable section
set_option maxHeartbeats 1500000

-- Start the sampling procedure with an arc; the last four slots have total load ≤ 8.
theorem arcSampling (b c d e w : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hw : 0 ≤ w) (inv : b*c*d*e*w=1) :
    5 ≤ w/1296 + 6*b+6*c+6*d+6*e := by
  have t := sampling (1/4) b c d e (4*w) (by norm_num) hb hc hd he
    (by linarith) (by linarith)
  linarith

theorem cap (s i c : ℝ) (hc : 0 ≤ c) (ci : c ≤ i) (cs : c ≤ s) (hs : s ≤ 2/7) :
    5/54 + 240*c*(s-c)^3 ≤ 6/35 + 2*i := by
  have h : 0 ≤ (2/7-c)^3 - (s-c)^3 := by
    have H := pow_le_pow_left₀ (sub_nonneg.mpr cs) (show s-c ≤ 2/7-c by linarith) 3
    exact sub_nonneg.mpr H
  have pos := mul_nonneg hc h
  have sq := mul_nonneg (sq_nonneg (c-1/28)) (sq_nonneg (c-11/28))
  linarith [sq_nonneg (c-1/28-1/98),sq_nonneg (c-1/28)]

theorem largeDegree (p f a v r : ℝ) (hp : 5/9 ≤ p)
    (seed : p - 2959345/1000000*f ≤ 486897/1000000)
    (shadow : p ≤ 3/5-12/5*a+3/5*v+6*(2/7*a-r)+2*r)
    (second : v ≤ 4/7*a) (cycles : f ≤ 6/35*a+2*r) : False := by linarith

theorem regular (p q : ℝ) (hp : 5/9 ≤ p) (lo : 1/7 < q)
    (shadow : p ≤ 3/5*(1-2*q)^2 + 8*q^2) : 21/100 < q := by
  by_contra! hf
  linarith [mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hf)]

#print axioms arcSampling
#print axioms cap
#print axioms largeDegree
#print axioms regular
end
end Circuit

namespace Circuit
-- a,b,c record x→y, y→z, z→x by 1, their reversals by 2, blank by 0.
-- Local prices are doubled to avoid fractions.
def price (j k : Nat) (face : Bool) : Int :=
  let om := (j == 1 && k == 0) || (j == 0 && k == 1)
  (if j == 0 && k == 0 then 2 else 0) +
  (if j == 2 && k == 2 then 4 else 0) +
  (if (j == 1 && k == 2) || (j == 2 && k == 1) then 2 else 0) +
  (if om then (if face then 4 else -2) else 0)
def check (a b c : Nat) (h : Bool) : Bool :=
  let src := fun j k => j == 1 && k == 2
  let rev := fun j => (3-j)%3
  (h && (src a c || src b a || src c b)) ||
    decide ((if h then 6 else 0 : Int) ≤
      price a (rev c) h + price b (rev a) h + price c (rev b) h)
theorem tables : ([0,1,2].all fun a => [0,1,2].all fun b =>
    [0,1,2].all fun c => [true,false].all fun h => check a b c h) = true := by decide +kernel

theorem window (p q : ℝ) (hp : 5/9 < p) (lo : 1/7 < q)
    (priceBound : p ≤ (1-2*q)^2 + 10*q^2 - 2*q*(1-2*q)) : 2/9 < q := by
  by_contra! hf
  linarith [mul_nonneg (show 0 ≤ q-1/9 by linarith) (sub_nonneg.mpr hf)]
#print axioms tables
#print axioms window
end Circuit
