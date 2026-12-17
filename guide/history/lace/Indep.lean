import Base
namespace Lace.Indep
open Finset
/- Coefficients of second variations on a support-minimal maximizing face. -/
lemma mixed (ij ii jj : ℤ) (ni : 0 ≤ ii) (nj : 0 ≤ jj) (edge : ij ≤ 1)
    (h : ii+jj-2*ij+1 < 0) : ij=1 ∧ ii=0 ∧ jj=0 := by omega
lemma block (x y z : ℤ) (nx : 0 ≤ x) (ny : 0 ≤ y) (nz : 0 ≤ z)
    (ux : x ≤ 1) (uy : y ≤ 1) (uz : z ≤ 1) (rep : x+z ≤ 1)
    (plus : -2+2*(1-x-y+z)<0) (minus : -2-2*(1-x-y+z)<0) :
    z=0 ∧ ((x=1 ∧ y=0) ∨ (x=0 ∧ y=1)) := by omega

/- Entire middle colour lies inside the independent set. -/
lemma whole {s c x y m u v : ℝ} (ns : 0 ≤ s) (sx : s+x ≤ 1) (cy : c+y ≤ 1)
    (ha : u ≤ 1-s^2-x^2) (hc : v ≤ 1-c^2-m^2) :
    u+v+2*(x+y+x*(1-y)+(1-x)*m+(1-s-x)*c) ≤ 5-(s+c)^2 := by
  linarith only [ha,hc,sq_nonneg (m+x-1),
    mul_nonneg (show 0 ≤ 1-x by linarith) (sub_nonneg.mpr cy)]

noncomputable def part (s t : ℝ) := 1-s^2+2*s*(1-t)+t^2-(max 0 (s+t-1))^2
lemma localBound {s t a p q : ℝ} (_hs : 0 ≤ s) (_ht : t ≤ 1) (ha : a ≤ 1-s)
    (hp : p ≤ 1-s^2-a^2) (hq : q ≤ s*(1-t)+a*t) :
    p + 2*q ≤ part s t := by
  unfold part
  rcases le_total (s+t-1) 0 with h|h
  · rw [max_eq_left h]; linarith [sq_nonneg (t-a)]
  · rw [max_eq_right h]
    linarith [mul_nonneg (show 0 ≤ 1-s-a by linarith) (show 0 ≤ 2*t-a-1+s by linarith)]
lemma cycle {s t u : ℝ} (ns : 0 ≤ s) (nt : 0 ≤ t) (nu : 0 ≤ u) (hs : s ≤ 1) (ht : t ≤ 1) (hu : u ≤ 1)
    (hi : 1 ≤ s+t+u) :
    part s t + part t u + part u s ≤ 5-(s+t+u-1)^2 := by
  unfold part
  by_cases h : s+t+u ≤ 2
  · let a := max 0 (1-s-t)
    let b := max 0 (1-t-u)
    let c := max 0 (1-u-s)
    have pa : 0 ≤ a := le_max_left _ _
    have pb : 0 ≤ b := le_max_left _ _
    have pc : 0 ≤ c := le_max_left _ _
    have w : a+b+c ≤ 2-(s+t+u) := by
      unfold a b c
      simp only [max_def]
      split_ifs <;> linarith
    have sym : ∀ x y : ℝ, (max 0 (x+y-1))^2+(max 0 (1-x-y))^2=(x+y-1)^2 := by
      intro x y
      simp only [max_def]
      split_ifs <;> try linarith
      all_goals try rw [show x+y-1 = 0 by linarith, show 1-x-y = 0 by linarith]
      all_goals ring
    have e := mul_self_le_mul_self (show 0 ≤ a+b+c by linarith) w
    unfold a b c at *
    linarith only [e,sym s t,sym t u,sym u s,mul_nonneg pa pb,mul_nonneg pb pc,mul_nonneg pc pa]
  · rw [max_eq_right (show 0 ≤ s+t-1 by linarith),max_eq_right (show 0 ≤ t+u-1 by linarith),
      max_eq_right (show 0 ≤ u+s-1 by linarith)]
    linarith [sq_nonneg (2-s-t-u)]

lemma first {s t a b c z p : ℝ}
    (ha : a ≤ 1-s^2+2*s*(1-t)) (hc : c ≤ 2)
    (hb : b ≤ 1-t^2-p+2*(z-(1-t)+p))
    (w : 2*z+p ≤ 2) :
    a+b+c ≤ 5-(s+t-1)^2 := by linarith
lemma second {s t a b c : ℝ}
    (ha : a ≤ 1-s^2-(1-s)^2+2*(1-s)*t)
    (hb : b ≤ 2-2*t^2) (hc : c ≤ 2) :
    a+b+c ≤ 5-(s+t-1)^2 := by linarith [sq_nonneg s,sq_nonneg t]

lemma rate {t s a z v : ℝ}
    (equal : (1-a)+s+v-((1-t)+z)=s+t-1) (dis : v+z ≤ 1) :
    v=z-1+a ∧ 2*z+a ≤ 2 := by constructor <;> linarith

lemma sumRate {V : Type} [Fintype V] (w v : V → ℝ) (t z : ℝ)
    (nn : ∀ i, 0 ≤ w i) (tw : ∑ i, w i = 1-t) (zero : 0 ≤ t) (p : z ≤ 1)
    (ev : ∀ i, v i = z-1+w i) (bound : ∀ i, 2*z+w i ≤ 2) :
    (t*z + ∑ i, w i*v i = z-(1-t)+∑ i, w i^2) ∧
    2*z+(∑ i, w i^2) ≤ 2 := by
  have e : ∑ i, w i*v i = (∑ i, w i)*(z-1)+∑ i, w i^2 := by
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [ev]; ring
  have f : ∑ i, w i^2 ≤ (∑ i, w i)*(2-2*z) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith [bound i]) (nn i)
  rw [tw] at e f
  constructor <;> linarith [mul_nonneg zero (sub_nonneg.mpr p)]
#print axioms cycle
#print axioms sumRate

/- At an interior maximum with minimal support the quadratic form is strictly
negative on every direction. Beyond two colours this one is nonnegative. -/
theorem twoBarrier {ii jj ij : ℝ} (a : 0 ≤ ii) (b : 0 ≤ jj) (c : ij ≤ 1) :
    0 ≤ ii+jj-2*ij+2 := by linarith
theorem pureEndpoint (a : ℝ) : 5-(a-1)^2-(a-2)^2 = 2*a*(3-a) := by ring
theorem sharpMiddle (s : ℝ) :
    2*(1-s)+2+2*s*(1-s)+2*s*s+1-s^2=5-((1+s)-1)^2 := by ring
theorem identity {a b t : ℝ} (t0 : 0 < t) (x1 : a*t+b*t^2 ≤ 0)
    (x2 : a*(-t)+b*(-t)^2 ≤ 0) : b ≤ 0 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos t0)
  linarith
#print axioms twoBarrier
lemma secondAll {s t z a b c : ℝ}
    (st : 1 ≤ s+t) (t1 : t ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (ha : a ≤ 1-s^2-(1-s)^2+2*(1-s)*t)
    (hb : b ≤ 1-t^2+2*(t*z+(1-t)*(1-z)))
    (hc : c ≤ 1+s^2+2*(1-s)*(1-z)) :
    a+b+c ≤ 5-(s+t-1)^2 := by
  linarith only [ha,hb,hc,mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr st),
    mul_nonneg z0 (sub_nonneg.mpr t1)]
#print axioms secondAll
