import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
namespace Transfer
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def E (w : A → ℝ) (f : A → ℝ) := ∑ i, w i * f i
lemma mono {w : A → ℝ} (hw : ∀ i, 0 ≤ w i) {f g : A → ℝ}
    (h : ∀ i, f i ≤ g i) : E w f ≤ E w g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
lemma pos {w : A → ℝ} (hw : ∀ i, 0 ≤ w i) {f : A → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ E w f := sum_nonneg fun i _ => mul_nonneg (hw i) (h i)
lemma addE (w : A → ℝ) (f g : A → ℝ) :
    E w (fun i => f i + g i) = E w f + E w g := by simp [E,mul_add,sum_add_distrib]
lemma subE (w : A → ℝ) (f g : A → ℝ) :
    E w (fun i => f i - g i) = E w f - E w g := by simp [E,mul_sub,sum_sub_distrib]
lemma mulE (w : A → ℝ) (c : ℝ) (f : A → ℝ) :
    E w (fun i => c * f i) = c * E w f := by
  unfold E; rw [mul_sum]; apply sum_congr rfl; intros; ring
lemma rmulE (w : A → ℝ) (c : ℝ) (f : A → ℝ) :
    E w (fun i => f i * c) = E w f * c := by simp [E,sum_mul,mul_assoc]
lemma constE {w : A → ℝ} (h : ∑ i, w i = 1) (v : ℝ) : E w (fun _ => v) = v := by
  simp [E,← sum_mul,h]
lemma swap (a : A → ℝ) (b : B → ℝ) (F : A → B → ℝ) :
    E a (fun x => E b (fun y => F x y)) = E b (fun y => E a (fun x => F x y)) := by
  unfold E; simp only [mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intros; apply sum_congr rfl; intros; ring
lemma cyc (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (F : A → B → C → ℝ) :
    E a (fun x => E b (fun y => E c (fun z => F x y z))) =
    E b (fun y => E c (fun z => E a (fun x => F x y z))) := by
  rw [swap a b]
  exact congrArg (E b) (funext fun y => swap a c (fun x z => F x y z))

def bit (v : ℝ) := v = 0 ∨ v = 1
def J (p q u : ℝ) := u / (p+q)
lemma split {p q u : ℝ} (h : u^2 ≤ p+q) :
    (p+q)*J p q u = u ∧ (p+q)*(J p q u)^2 ≤ 1 := by
  rcases (sq_nonneg u).trans h |>.eq_or_lt with e|e
  · have hu : u = 0 := by nlinarith
    simp [J,hu]
  · unfold J
    have hz := ne_of_gt e
    have r := mul_div_cancel₀ u hz
    constructor
    · exact r
    · apply le_of_mul_le_mul_left _ e
      calc
        _ = ((p+q)*(u/(p+q)))^2 := by ring
        _ = u^2 := by rw [r]
        _ ≤ _ := by linarith
lemma localCost (p q r a b c i j k h : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : (p+q)*a^2 ≤ 1) (hb : (p+r)*b^2 ≤ 1) (hc : (q+r)*c^2 ≤ 1)
    (hi : bit i) (hj : bit j) (hk : bit k) (hh : h ≤ 1) (hit : h ≤ i+j+k) :
    p*(i*a)*(j*b) + q*(i*a)*(k*c) + r*(j*b)*(k*c) + h + i*j*k/2 ≤ i+j+k := by
  have P := mul_nonneg hp (sq_nonneg (a-b))
  have Q := mul_nonneg hq (sq_nonneg (a-c))
  have R := mul_nonneg hr (sq_nonneg (b-c))
  have p1 := mul_nonneg hp (sq_nonneg a)
  have p2 := mul_nonneg hp (sq_nonneg b)
  have q1 := mul_nonneg hq (sq_nonneg a)
  have q2 := mul_nonneg hq (sq_nonneg c)
  have r1 := mul_nonneg hr (sq_nonneg b)
  have r2 := mul_nonneg hr (sq_nonneg c)
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one] <;> linarith

def E2 (a : A → ℝ) (b : B → ℝ) (F : A → B → ℝ) := E a (fun x => E b (F x))
def E3 (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (F : A → B → C → ℝ) :=
  E a (fun x => E b (fun y => E c (F x y)))
lemma cyclicBound {a : A → ℝ} (ha : ∀ x, 0 ≤ a x)
    (F V : A → A → A → ℝ) (h : ∀ x y z, V x y z ≤ F x y z + F y z x + F z x y) :
    E3 a a a V ≤ 3 * E3 a a a F := by
  have m := mono ha fun x => mono ha fun y => mono ha fun z => h x y z
  simp only [addE] at m
  have s := cyc a a a F
  have t := cyc a a a (fun x y z => F z x y)
  unfold E3
  linarith
lemma averageSplit (a p : A → ℝ) (K Q : A → A → ℝ)
    (h : ∀ x y, Q x y = p x * K x y + p y * K y x) :
    E2 a a Q = 2 * E a (fun x => p x * E a (K x)) := by
  have t := swap a a (fun x y => p y * K y x)
  simp only [mulE] at t
  unfold E2
  have hh : Q = fun x y => p x * K x y + p y * K y x := funext fun x => funext fun y => h x y
  rw [hh]
  simp only [addE,mulE]
  linarith
def tri (D : A → A → ℝ) (x y z : A) := D x y * D x z * D y z
def flow (D : A → A → ℝ) (p : A → ℝ) (g : A → A → ℝ) (x y : A) :=
  D x y * J (p x) (p y) (g x y)
def residue (a p : A → ℝ) (K : A → A → ℝ) := E a fun x => p x * (1 - E a (K x))^2

theorem transfer {a : A → ℝ} (ha : ∀ i, 0 ≤ a i) (na : ∑ i, a i = 1)
    (H : A → A → A → ℝ) (D g : A → A → ℝ) (p : A → ℝ)
    (d : ∀ i j, bit (D i j)) (sd : ∀ i j, D i j = D j i)
    (sg : ∀ i j, g i j = g j i) (hp : ∀ i, 0 ≤ p i)
    (bound : ∀ i j, (g i j)^2 ≤ p i + p j)
    (hh : ∀ i j k, H i j k ≤ 1) (hit : ∀ i j k, H i j k ≤ D i j + D i k + D j k) :
    E3 a a a H + E3 a a a (tri D)/2 + 3 * E2 a a (fun x y => D x y*g x y)
      + 3 * residue a p (flow D p g) ≤ 3*E2 a a D + 3*E a p := by
  let K := flow D p g
  have symm (i j : A) : K i j = K j i := by
    unfold K flow J
    rw [sd i j,sg i j,add_comm (p i)]
  let F := fun x y z => D x y - p x*K x y*K x z
  have step := cyclicBound ha F (fun i j k => H i j k + (1/2)*tri D i j k) (by
    intro i j k
    unfold F tri
    rw [symm j i,symm k i,symm k j,sd k i]
    have z := localCost (p i) (p j) (p k) _ _ _ _ _ _ _ (hp i) (hp j) (hp k)
      (split (bound i j)).2 (split (bound i k)).2 (split (bound j k)).2
      (d i j) (d i k) (d j k) (hh i j k) (hit i j k)
    unfold K flow
    linarith)
  have ss := averageSplit a p K (fun x y => D x y * g x y) (by
    intro x y
    rw [←symm x y]
    unfold K flow
    have t := (split (bound x y)).1
    calc
      _ = D x y * ((p x + p y) * J (p x) (p y) (g x y)) := by rw [t]
      _ = _ := by ring)
  have ef : E3 a a a F = E2 a a D - E a (fun x => p x * (E a (K x))^2) := by
    unfold E3 F E2
    simp only [subE,constE na,mulE,rmulE]
    simp only [sq,mul_assoc]
  have r : residue a p K = E a p - 2 * E a (fun x => p x * E a (K x))
      + E a (fun x => p x * (E a (K x))^2) := by
    unfold residue
    have t (x : A) : p x * (1 - E a (K x))^2 =
        p x - 2 * (p x * E a (K x)) + p x * (E a (K x))^2 := by ring
    simp only [t,addE,subE,mulE]
  rw [ef] at step
  rw [ss,r]
  simp only [E3,addE,mulE] at step ⊢
  linarith
#print axioms transfer

lemma bit.pos {v : ℝ} (h : bit v) : 0 ≤ v := by rcases h with rfl|rfl <;> norm_num
lemma bit.le {v : ℝ} (h : bit v) : v ≤ 1 := by rcases h with rfl|rfl <;> norm_num
lemma bit.miss {v : ℝ} (h : bit v) : bit (1-v) := by
  rcases h with rfl|rfl <;> simp [bit]

structure Prob (X : Type) [Fintype X] where
  w : X → ℝ
  pos : ∀ i, 0 ≤ w i
  tot : ∑ i, w i = 1

-- Average a pointwise pair conflict over two independent C vertices.
lemma rect (c : Prob C) (L : C → ℝ) (D D' : C → C → ℝ)
    (h : ∀ u v, L u * L v ≤ D u v + D' u v) :
    (E c.w L)^2 ≤ E2 c.w c.w D + E2 c.w c.w D' := by
  have s := mono c.pos fun u => mono c.pos fun v => h u v
  simp only [addE,mulE,rmulE] at s
  simpa only [E2,sq] using s

-- The order of the repeated colour comes first in every table.
structure Board (A B C : Type) where
  H : A → A → A → ℝ
  I : B → B → B → ℝ
  U : A → A → B → ℝ
  V : B → B → C → ℝ
  W : C → C → A → ℝ
  G : A → A → C → ℝ
  R : A → B → C → ℝ
  bitsU : ∀ x y b, bit (U x y b)
  bitsW : ∀ u v x, bit (W u v x)
  bitsG : ∀ x y c, bit (G x y c)
  symU : ∀ x y b, U x y b = U y x b
  symG : ∀ x y c, G x y c = G y x c
  symV : ∀ i j c, V i j c = V j i c
  Hle : ∀ x y z, H x y z ≤ 1
  aaab : ∀ x y z b, H x y z + U x y b + U x z b + U y z b ≤ 3
  bbbc : ∀ i j k c, I i j k + V i j c + V i k c + V j k c ≤ 3
  aacc : ∀ x y u v, G x y u + G x y v + W u v x + W u v y ≤ 3
  aabc : ∀ x y i u, U x y i + G x y u + R x i u + R y i u ≤ 3
  Rle : ∀ x i u, R x i u ≤ 1

namespace Board
variable (F : Board A B C) (a : Prob A) (b : Prob B) (c : Prob C)
def d (x : A) := E2 c.w c.w fun u v => 1-F.W u v x
def g (x y : A) := E c.w (F.G x y)
def D (i : B) (x y : A) := 1-F.U x y i
def rem (i : B) := E3 a.w a.w a.w (tri (F.D i))/2 +
    3*residue a.w (F.d c) (flow (F.D i) (F.d c) (F.g c))

lemma dpos (x : A) : 0 ≤ F.d c x :=
  pos c.pos fun u => pos c.pos fun v => (F.bitsW u v x).miss.pos
lemma gbound (x y : A) : (F.g c x y)^2 ≤ F.d c x + F.d c y := by
  apply rect c (F.G x y) (fun u v => 1-F.W u v x) (fun u v => 1-F.W u v y)
  intro u v
  have t := F.aacc x y u v
  have p := (F.bitsW u v x).le
  have q := (F.bitsW u v y).le
  rcases F.bitsG x y u with z|z <;> rcases F.bitsG x y v with w|w <;>
    rw [z,w] <;> linarith
lemma rempos (i : B) : 0 ≤ F.rem a c i := by
  have k (x y : A) : 0 ≤ F.D i x y := (F.bitsU x y i).miss.pos
  have t : 0 ≤ E3 a.w a.w a.w (tri (F.D i)) :=
    pos a.pos fun x => pos a.pos fun y => pos a.pos fun z =>
      mul_nonneg (mul_nonneg (k x y) (k x z)) (k y z)
  have r : 0 ≤ residue a.w (F.d c) (flow (F.D i) (F.d c) (F.g c)) :=
    pos a.pos fun x => mul_nonneg (F.dpos c x) (sq_nonneg _)
  unfold rem; linarith
lemma localBound (i : B) :
    E3 a.w a.w a.w F.H + 3*E2 a.w a.w (fun x y => F.U x y i) +
    3 * E2 a.w a.w (fun x y => F.D i x y * F.g c x y) + F.rem a c i ≤
    3 + 3*E a.w (F.d c) := by
  have z := transfer a.pos a.tot F.H (F.D i) (F.g c) (F.d c)
    (fun x y => (F.bitsU x y i).miss)
    (fun x y => by unfold D; rw [F.symU x y i])
    (fun x y => by unfold g; congr 1; exact funext (F.symG x y))
    (F.dpos c) (F.gbound c) F.Hle
    (fun x y k => by unfold D; linarith [F.aaab x y k i])
  have h : E2 a.w a.w (F.D i) = 1 - E2 a.w a.w (fun x y => F.U x y i) := by
    unfold E2 D; simp only [subE,constE a.tot]
  unfold rem
  linarith
lemma rainbow (i : B) :
    E2 a.w a.w (F.g c) ≤ E2 a.w a.w (fun x y => F.D i x y * F.g c x y) +
    2 * (1 - E a.w (fun x => E c.w (F.R x i))) := by
  have h (x y : A) (u : C) : F.G x y u ≤ F.D i x y * F.G x y u +
      (1 - F.R x i u) + (1 - F.R y i u) := by
    have p := F.aabc x y i u
    have q := F.Rle x i u
    have r := F.Rle y i u
    unfold D
    rcases F.bitsU x y i with z|z <;> rw [z] <;> linarith
  have z := mono a.pos fun x => mono a.pos fun y => mono c.pos fun u => h x y u
  simp only [addE,subE,mulE,constE a.tot,constE c.tot] at z
  unfold E2 g
  linarith

lemma core :
    E3 a.w a.w a.w F.H + 3*E3 a.w a.w b.w F.U + 3*E3 a.w a.w c.w F.G +
    6*E3 a.w b.w c.w F.R + 3*E3 c.w c.w a.w F.W + E b.w (F.rem a c) ≤ 12 := by
  have m (i : B) :
      E3 a.w a.w a.w F.H + 3*E2 a.w a.w (fun x y => F.U x y i) +
      3 * E2 a.w a.w (F.g c) + 6 * E a.w (fun x => E c.w (F.R x i)) +
      F.rem a c i ≤ 9 + 3*E a.w (F.d c) := by
    linarith [F.localBound a c i, F.rainbow a c i]
  have t := mono b.pos m
  simp only [addE,mulE,constE b.tot] at t
  have u := cyc b.w a.w a.w (fun i x y => F.U x y i)
  have r := swap b.w a.w (fun i x => E c.w (F.R x i))
  have ww := cyc a.w c.w c.w (fun x i j => F.W i j x)
  have v : E a.w (F.d c) = 1 - E3 c.w c.w a.w F.W := by
    unfold d E2 E3
    simp only [subE,constE a.tot,constE c.tot]
    rw [ww]
  rw [v] at t
  unfold E2 g at t
  unfold E3 at *
  linarith

lemma other : E3 b.w b.w b.w F.I + 3*E3 b.w b.w c.w F.V ≤ 3 := by
  have h (i j k : B) :
      F.I i j k ≤ (1-E c.w (F.V i j)) + (1-E c.w (F.V j k)) + (1-E c.w (F.V k i)) := by
    have t := mono c.pos fun u => F.bbbc i j k u
    simp only [addE,constE c.tot] at t
    have e : F.V k i = F.V i k := funext (F.symV k i)
    rw [e]
    linarith
  have t := cyclicBound b.pos (fun i j _ => 1-E c.w (F.V i j)) F.I h
  unfold E3 at *
  simp only [subE,constE b.tot] at t
  linarith

def density := (E3 a.w a.w a.w F.H + E3 b.w b.w b.w F.I +
    3 * (E3 a.w a.w b.w F.U + E3 b.w b.w c.w F.V + E3 c.w c.w a.w F.W +
         E3 a.w a.w c.w F.G) + 6 * E3 a.w b.w c.w F.R)/27
theorem fiveNinths : F.density a b c ≤ 5/9 := by
  have r := pos b.pos (F.rempos a c)
  unfold density
  linarith [F.core a b c,F.other b c,r]
#print axioms fiveNinths
end Board
end
end Transfer
